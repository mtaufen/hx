use std::collections::{HashMap, HashSet};
use strata::val64::Val64;
use crate::collation::cmp_val64_exact;
use crate::collation::val64_to_key16;
use crate::db::SlateError;
use crate::query::{DbView, QueryScratch, Relation, eval_clauses_with_rules};
use crate::query_ast::{RuleDef, RuleSet, Term, WhereClause};
use crate::storage::Storage;

pub type DerivedRelMap = HashMap<String, Vec<Vec<u64>>>;

/// Compute strata assignment per rule name via Bellman-Ford / dependency analysis.
/// Positive `RuleCall` edges require `stratum(head) >= stratum(callee)`.
/// Negative (`Not` / `NotJoin`) `RuleCall` edges require `stratum(head) > stratum(callee)`.
/// Any cycle through negation returns `Err(SlateError::UnstratifiableRules)`.
pub fn stratify_rules(rules: &RuleSet) -> Result<Vec<Vec<usize>>, SlateError> {
    let mut name_to_id: HashMap<String, usize> = HashMap::new();
    let mut id_to_name: Vec<String> = Vec::new();
    for r in &rules.rules {
        if !name_to_id.contains_key(&r.name) {
            let id = id_to_name.len();
            name_to_id.insert(r.name.clone(), id);
            id_to_name.push(r.name.clone());
        }
    }
    let n = id_to_name.len();
    if n == 0 {
        return Ok(Vec::new());
    }

    let mut edges: Vec<(usize, usize, bool)> = Vec::new(); // (head_id, body_id, is_neg)
    for r in &rules.rules {
        let hid = name_to_id[&r.name];
        collect_rule_edges(&r.body, hid, false, &name_to_id, &mut edges);
    }

    let mut stratum = vec![0usize; n];
    for _ in 0..=n {
        let mut changed = false;
        for &(h, b, neg) in &edges {
            let req = if neg { stratum[b] + 1 } else { stratum[b] };
            if stratum[h] < req {
                stratum[h] = req;
                changed = true;
                if stratum[h] > n {
                    return Err(SlateError::UnstratifiableRules(format!(
                        "negation cycle involving rule `{}`",
                        id_to_name[h]
                    )));
                }
            }
        }
        if !changed {
            break;
        }
    }

    let max_s = *stratum.iter().max().unwrap_or(&0);
    let mut strata_rule_indices = vec![Vec::new(); max_s + 1];
    for (r_idx, r) in rules.rules.iter().enumerate() {
        let s = stratum[name_to_id[&r.name]];
        strata_rule_indices[s].push(r_idx);
    }
    Ok(strata_rule_indices)
}

fn collect_rule_edges(
    clauses: &[WhereClause],
    head_id: usize,
    in_neg: bool,
    name_to_id: &HashMap<String, usize>,
    edges: &mut Vec<(usize, usize, bool)>,
) {
    for c in clauses {
        match c {
            WhereClause::RuleCall { name, .. } => {
                if let Some(&bid) = name_to_id.get(name) {
                    edges.push((head_id, bid, in_neg));
                }
            }
            WhereClause::Or(branches) | WhereClause::OrJoin { branches, .. } => {
                for br in branches {
                    collect_rule_edges(br, head_id, in_neg, name_to_id, edges);
                }
            }
            WhereClause::Not(inner) | WhereClause::NotJoin { clauses: inner, .. } => {
                collect_rule_edges(inner, head_id, true, name_to_id, edges);
            }
            _ => {}
        }
    }
}

fn count_rule_calls(clauses: &[WhereClause], target_names: &HashSet<String>) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    for (idx, c) in clauses.iter().enumerate() {
        if let WhereClause::RuleCall { name, .. } = c {
            if target_names.contains(name) {
                out.push((idx, name.clone()));
            }
        }
    }
    out
}

fn project_head_tuples(rule: &RuleDef, rel: &Relation) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(rel.rows.len());
    let mut idxs = Vec::with_capacity(rule.head_vars.len());
    for hv in &rule.head_vars {
        match rel.var_index(*hv) {
            Some(i) => idxs.push(i),
            None => return Vec::new(),
        }
    }
    for row in &rel.rows {
        let mut tup = Vec::with_capacity(idxs.len());
        for &i in &idxs {
            tup.push(row[i]);
        }
        out.push(tup);
    }
    out
}

fn tuple_equal<S: Storage>(view: &DbView<'_, S>, a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0..a.len() {
        if a[i] == b[i] {
            continue;
        }
        let va = Val64 { raw: a[i] };
        let vb = Val64 { raw: b[i] };
        let ka = val64_to_key16(&view.store.arena, 0, va);
        let kb = val64_to_key16(&view.store.arena, 0, vb);
        if cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb) != 0 {
            return false;
        }
    }
    true
}

fn contains_tuple<S: Storage>(view: &DbView<'_, S>, set: &[Vec<u64>], cand: &[u64]) -> bool {
    for existing in set {
        if tuple_equal(view, existing, cand) {
            return true;
        }
    }
    false
}

/// Evaluate all rules in stratified semi-naive fixpoint order.
pub fn evaluate_rules<S: Storage>(
    view: &DbView<'_, S>,
    rules: &RuleSet,
    scratch: &mut QueryScratch,
) -> Result<DerivedRelMap, SlateError> {
    let mut total: DerivedRelMap = HashMap::new();
    if rules.rules.is_empty() {
        return Ok(total);
    }
    let strata = stratify_rules(rules)?;

    for stratum_rule_idxs in strata {
        if stratum_rule_idxs.is_empty() {
            continue;
        }
        let mut stratum_names: HashSet<String> = HashSet::new();
        for &ri in &stratum_rule_idxs {
            stratum_names.insert(rules.rules[ri].name.clone());
            total.entry(rules.rules[ri].name.clone()).or_default();
        }

        let mut delta: DerivedRelMap = HashMap::new();
        for nm in &stratum_names {
            delta.insert(nm.clone(), Vec::new());
        }

        // Base evaluation (iteration 0): evaluate rules using previously computed strata
        // and any ground/EDB base cases.
        for &ri in &stratum_rule_idxs {
            let rule = &rules.rules[ri];
            let has_rec = !count_rule_calls(&rule.body, &stratum_names).is_empty();
            // Even recursive rules may have a non-recursive clause OR rely on base facts in this stratum;
            // evaluate once with current `total`.
            let rel = eval_clauses_with_rules(view, &rule.body, None, &total, None, scratch)?;
            let tups = project_head_tuples(rule, &rel);
            let t_vec = total.get_mut(&rule.name).unwrap();
            let d_vec = delta.get_mut(&rule.name).unwrap();
            for tup in tups {
                if !contains_tuple(view, t_vec, &tup) {
                    t_vec.push(tup.clone());
                    d_vec.push(tup);
                }
            }
            let _ = has_rec;
        }

        // Semi-naive fixpoint loop: expand using delta tuples until convergence
        let mut iter = 0usize;
        const MAX_FIXPOINT_ITERS: usize = 4096;
        while delta.values().any(|v| !v.is_empty()) {
            iter += 1;
            if iter > MAX_FIXPOINT_ITERS {
                return Err(SlateError::InvalidQuery(
                    "rule fixpoint exceeded MAX_FIXPOINT_ITERS".into(),
                ));
            }
            let mut next_delta: DerivedRelMap = HashMap::new();
            for nm in &stratum_names {
                next_delta.insert(nm.clone(), Vec::new());
            }

            for &ri in &stratum_rule_idxs {
                let rule = &rules.rules[ri];
                let rec_calls = count_rule_calls(&rule.body, &stratum_names);
                if rec_calls.is_empty() {
                    continue;
                }
                for (clause_idx, callee_name) in rec_calls {
                    let delta_tups = match delta.get(&callee_name) {
                        Some(v) if !v.is_empty() => v,
                        _ => continue,
                    };
                    let override_pair = (clause_idx, delta_tups.as_slice());
                    let rel = eval_clauses_with_rules(
                        view,
                        &rule.body,
                        None,
                        &total,
                        Some(override_pair),
                        scratch,
                    )?;
                    let tups = project_head_tuples(rule, &rel);
                    let t_vec = total.get(&rule.name).unwrap();
                    let nd_vec = next_delta.get_mut(&rule.name).unwrap();
                    for tup in tups {
                        if !contains_tuple(view, t_vec, &tup)
                            && !contains_tuple(view, nd_vec, &tup)
                        {
                            nd_vec.push(tup);
                        }
                    }
                }
            }

            for (nm, nd) in &next_delta {
                if !nd.is_empty() {
                    total.get_mut(nm).unwrap().extend(nd.iter().cloned());
                }
            }
            delta = next_delta;
        }
    }

    Ok(total)
}

#[allow(dead_code)]
fn _unused_term(_t: &Term) {}
