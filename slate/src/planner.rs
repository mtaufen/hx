use std::collections::HashSet;
use strata::strata::StrataStore;
use strata::val64::{I48_MAX, I48_MIN, Val64, encode_i48};
use crate::collation::{CollationKey16, RANK_STR, cmp_key16, encode_bytes_key16, max_key16, val64_to_key16, zero_key16};
use crate::lsm::Manifest;
use crate::query_ast::{AttrSpec, PredOp, QueryVal, Term, Var, WhereClause};
use crate::schema::SchemaRegistry;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum IndexChoice {
    EavPoint,   // bound e, bound a
    EavEntity,  // bound e, unbound a
    AveExact,   // bound a, bound v
    AveRange,   // bound a, pushed-down key16 range
    AveAttr,    // bound a, unbound v
    VaeRef,     // bound v_ref (is_ref), optional a
    FullScan,   // fallback EAV full scan
}

#[derive(Clone, Debug)]
pub struct AveRangeHint {
    pub lo_k: CollationKey16,
    pub hi_k: CollationKey16,
    pub lo_val: Option<QueryVal>,
    pub lo_inc: bool,
    pub hi_val: Option<QueryVal>,
    pub hi_inc: bool,
    pub prefix_str: Option<String>,
}

#[derive(Clone, Debug)]
pub struct PlannedStep {
    pub clause_idx: usize,
    pub index_choice: IndexChoice,
    pub ave_range: Option<AveRangeHint>,
    pub est_cost: u64,
}

#[derive(Clone, Debug)]
pub struct QueryPlan {
    pub steps: Vec<PlannedStep>,
}

pub fn query_val_to_key16(qv: &QueryVal) -> Option<CollationKey16> {
    match qv {
        QueryVal::Nil => Some(zero_key16(crate::collation::RANK_NIL)),
        QueryVal::Bool(b) => {
            let mut k = zero_key16(crate::collation::RANK_BOOL);
            k.bytes[1] = if *b { 1 } else { 0 };
            Some(k)
        }
        QueryVal::Int(i) => Some(crate::collation::encode_i64_key16(*i)),
        QueryVal::UInt(u) => Some(crate::collation::encode_u64_key16(*u)),
        QueryVal::Float(f) => Some(crate::collation::encode_f64_bits_key16(f.to_bits())),
        QueryVal::Str(s) => Some(encode_bytes_key16(RANK_STR, s.as_bytes())),
        QueryVal::Bin(b) => Some(encode_bytes_key16(crate::collation::RANK_BIN, b)),
        QueryVal::Raw(w) => {
            let v = Val64 { raw: *w };
            if matches!(
                strata::val64::val_tag(v),
                strata::val64::ValTag::Ref44
            ) {
                None
            } else {
                let empty_arena = strata::arena::Arena::new();
                Some(val64_to_key16(&empty_arena, 0, v))
            }
        }
    }
}

pub fn query_val_to_inline_val64(qv: &QueryVal) -> Option<Val64> {
    match qv {
        QueryVal::Nil => Some(strata::val64::val_nil()),
        QueryVal::Bool(b) => Some(strata::val64::val_bool(*b)),
        QueryVal::Int(i) if *i >= I48_MIN && *i <= I48_MAX => Some(encode_i48(*i)),
        QueryVal::UInt(u) if *u <= I48_MAX as u64 => Some(encode_i48(*u as i64)),
        QueryVal::Float(f) => Some(strata::val64::canonicalize_f64_bits(f.to_bits())),
        QueryVal::Raw(w) => Some(Val64 { raw: *w }),
        _ => None,
    }
}

fn str_prefix_hi_key16(prefix: &str) -> CollationKey16 {
    let bytes = prefix.as_bytes();
    if bytes.is_empty() {
        return max_key16(RANK_STR);
    }
    let mut hi = encode_bytes_key16(RANK_STR, bytes);
    let plen = bytes.len().min(14);
    // Increment the last prefix byte (saturating into 0xFF tail) to form an inclusive upper bound
    let mut carry = true;
    for idx in (1..=plen).rev() {
        if carry {
            if hi.bytes[idx] < 0xFF {
                hi.bytes[idx] += 1;
                carry = false;
            } else {
                hi.bytes[idx] = 0xFF;
            }
        }
    }
    if carry {
        return max_key16(RANK_STR);
    }
    for idx in (plen + 1)..16 {
        hi.bytes[idx] = 0xFF;
    }
    hi
}

fn extract_var_bounds(clauses: &[WhereClause], target_var: Var) -> Option<AveRangeHint> {
    let mut hint = AveRangeHint {
        lo_k: zero_key16(0),
        hi_k: max_key16(255),
        lo_val: None,
        lo_inc: true,
        hi_val: None,
        hi_inc: true,
        prefix_str: None,
    };
    let mut found = false;

    for c in clauses {
        if let WhereClause::Pred { op, lhs, rhs } = c {
            let (var, swapped, val) = match (lhs, rhs) {
                (Term::Var(v), Term::Const(qv)) if *v == target_var => (*v, false, qv),
                (Term::Const(qv), Term::Var(v)) if *v == target_var => (*v, true, qv),
                _ => continue,
            };
            let _ = var;
            let eff_op = if swapped {
                match op {
                    PredOp::Lt => PredOp::Gt,
                    PredOp::Le => PredOp::Ge,
                    PredOp::Gt => PredOp::Lt,
                    PredOp::Ge => PredOp::Le,
                    other => *other,
                }
            } else {
                *op
            };
            match eff_op {
                PredOp::Eq => {
                    if let Some(k) = query_val_to_key16(val) {
                        hint.lo_k = k;
                        hint.hi_k = k;
                        hint.lo_val = Some(val.clone());
                        hint.hi_val = Some(val.clone());
                        hint.lo_inc = true;
                        hint.hi_inc = true;
                        found = true;
                    }
                }
                PredOp::Ge | PredOp::Gt => {
                    if let Some(k) = query_val_to_key16(val) {
                        if !found || cmp_key16(&k, &hint.lo_k) > 0 {
                            hint.lo_k = k;
                            hint.lo_val = Some(val.clone());
                            hint.lo_inc = eff_op == PredOp::Ge;
                        }
                        if hint.hi_val.is_none() && !found {
                            hint.hi_k = max_key16(k.bytes[0]);
                        }
                        found = true;
                    }
                }
                PredOp::Le | PredOp::Lt => {
                    if let Some(k) = query_val_to_key16(val) {
                        if !found || cmp_key16(&k, &hint.hi_k) < 0 {
                            hint.hi_k = k;
                            hint.hi_val = Some(val.clone());
                            hint.hi_inc = eff_op == PredOp::Le;
                        }
                        if hint.lo_val.is_none() && !found {
                            hint.lo_k = zero_key16(k.bytes[0]);
                        }
                        found = true;
                    }
                }
                PredOp::StrStartsWith => {
                    if let QueryVal::Str(pref) = val {
                        let lo = encode_bytes_key16(RANK_STR, pref.as_bytes());
                        let hi = str_prefix_hi_key16(pref);
                        hint.lo_k = lo;
                        hint.hi_k = hi;
                        hint.lo_inc = true;
                        hint.hi_inc = true;
                        hint.prefix_str = Some(pref.clone());
                        found = true;
                    }
                }
                _ => {}
            }
        }
    }
    if found { Some(hint) } else { None }
}

fn clause_required_vars(c: &WhereClause) -> Vec<Var> {
    match c {
        WhereClause::Pred { lhs, rhs, .. } => {
            let mut vs = Vec::new();
            if let Term::Var(v) = lhs { vs.push(*v); }
            if let Term::Var(v) = rhs { vs.push(*v); }
            vs
        }
        WhereClause::Not(inner) => {
            let mut vs = Vec::new();
            for ic in inner {
                collect_clause_vars(ic, &mut vs);
            }
            vs
        }
        WhereClause::NotJoin { join_vars, .. } => join_vars.clone(),
        _ => Vec::new(),
    }
}

fn push_term_var(t: &Term, out: &mut Vec<Var>) {
    if let Term::Var(v) = t {
        if !out.contains(v) {
            out.push(*v);
        }
    }
}

pub fn collect_clause_vars(c: &WhereClause, out: &mut Vec<Var>) {
    match c {
        WhereClause::Pattern { e, a, v } => {
            push_term_var(e, out);
            if let AttrSpec::Var(av) = a {
                if !out.contains(av) { out.push(*av); }
            }
            push_term_var(v, out);
        }
        WhereClause::Pred { lhs, rhs, .. } => {
            push_term_var(lhs, out);
            push_term_var(rhs, out);
        }
        WhereClause::InColl { var, .. } => {
            if !out.contains(var) { out.push(*var); }
        }
        WhereClause::Or(branches) | WhereClause::OrJoin { branches, .. } => {
            for br in branches {
                for bc in br {
                    collect_clause_vars(bc, out);
                }
            }
        }
        WhereClause::Not(inner) | WhereClause::NotJoin { clauses: inner, .. } => {
            for ic in inner {
                collect_clause_vars(ic, out);
            }
        }
        WhereClause::RuleCall { args, .. } => {
            for a in args {
                push_term_var(a, out);
            }
        }
    }
}

fn est_attr_eq(manifest: &Manifest, aid: u32, k: &CollationKey16) -> u64 {
    let block_est = manifest.ave.estimate_range(aid, k, k).max(1);
    if let Some(sk) = manifest.sketches.get(&aid) {
        let sk_est = sk.estimate_eq_v().max(1);
        sk_est.min(block_est)
    } else {
        block_est
    }
}

fn est_attr_range(manifest: &Manifest, aid: u32, lo: &CollationKey16, hi: &CollationKey16) -> u64 {
    let block_est = manifest.ave.estimate_range(aid, lo, hi).max(1);
    if let Some(sk) = manifest.sketches.get(&aid) {
        let sk_est = sk.estimate_range_v(&lo.bytes, &hi.bytes).max(1);
        sk_est.min(block_est)
    } else {
        block_est
    }
}

fn est_attr_total(manifest: &Manifest, aid: u32) -> u64 {
    if let Some(sk) = manifest.sketches.get(&aid) {
        if sk.total_rows > 0 {
            return sk.total_rows;
        }
    }
    manifest.ave.estimate_range(aid, &zero_key16(0), &max_key16(255)).max(1)
}

/// Cost-based greedy query planner using Manifest `(min, max, count)` statistics,
/// HyperLogLog + EquiDepthHist sketches, and predicate push-down to AVE range scans.
pub fn plan_clauses(
    clauses: &[WhereClause],
    initially_bound: &HashSet<Var>,
    manifest: &Manifest,
    store: &StrataStore,
    schema: &SchemaRegistry,
) -> QueryPlan {
    let n = clauses.len();
    let mut used = vec![false; n];
    let mut bound = initially_bound.clone();
    let mut steps = Vec::with_capacity(n);

    for _ in 0..n {
        let mut best_idx: Option<usize> = None;
        let mut best_cost = u64::MAX;
        let mut best_choice = IndexChoice::FullScan;
        let mut best_range: Option<AveRangeHint> = None;

        for idx in 0..n {
            if used[idx] {
                continue;
            }
            let c = &clauses[idx];
            match c {
                WhereClause::Pred { .. } | WhereClause::Not(_) | WhereClause::NotJoin { .. } => {
                    let req = clause_required_vars(c);
                    let all_bound = req.iter().all(|v| bound.contains(v));
                    let cost = if all_bound { 1 } else { u64::MAX / 2 };
                    if cost < best_cost {
                        best_cost = cost;
                        best_idx = Some(idx);
                        best_choice = IndexChoice::FullScan;
                        best_range = None;
                    }
                }
                WhereClause::InColl { var, vals } => {
                    let all_inline = vals
                        .iter()
                        .all(|qv| query_val_to_inline_val64(qv).is_some());
                    let cost = if bound.contains(var) {
                        2
                    } else if all_inline {
                        (vals.len() as u64).max(1) + 20
                    } else {
                        u64::MAX / 2
                    };
                    if cost < best_cost {
                        best_cost = cost;
                        best_idx = Some(idx);
                        best_choice = IndexChoice::FullScan;
                        best_range = None;
                    }
                }
                WhereClause::Or(branches) => {
                    let cost = 50u64.saturating_mul(branches.len().max(1) as u64);
                    if cost < best_cost {
                        best_cost = cost;
                        best_idx = Some(idx);
                        best_choice = IndexChoice::FullScan;
                        best_range = None;
                    }
                }
                WhereClause::OrJoin { branches, .. } => {
                    let cost = 50u64.saturating_mul(branches.len().max(1) as u64);
                    if cost < best_cost {
                        best_cost = cost;
                        best_idx = Some(idx);
                        best_choice = IndexChoice::FullScan;
                        best_range = None;
                    }
                }
                WhereClause::RuleCall { args, .. } => {
                    let bound_args = args.iter().filter(|t| match t {
                        Term::Const(_) => true,
                        Term::Var(v) => bound.contains(v),
                        Term::Wildcard => false,
                    }).count();
                    let cost = if bound_args > 0 { 20 } else { 200 };
                    if cost < best_cost {
                        best_cost = cost;
                        best_idx = Some(idx);
                        best_choice = IndexChoice::FullScan;
                        best_range = None;
                    }
                }
                WhereClause::Pattern { e, a, v } => {
                    let e_bound = match e {
                        Term::Const(_) => true,
                        Term::Var(ev) => bound.contains(ev),
                        Term::Wildcard => false,
                    };
                    let v_bound = match v {
                        Term::Const(_) => true,
                        Term::Var(vv) => bound.contains(vv),
                        Term::Wildcard => false,
                    };
                    let aid_opt = match a {
                        AttrSpec::Id(id) => Some(*id),
                        AttrSpec::Name(nm) => store.syms.lookup(nm.as_bytes()),
                        AttrSpec::Var(_) => None,
                    };
                    let noindex = aid_opt.map(|id| schema.get(id).noindex).unwrap_or(false);
                    let is_ref = aid_opt.map(|id| schema.get(id).is_ref).unwrap_or(false);

                    let range_hint = if let Term::Var(vv) = v {
                        if !v_bound && aid_opt.is_some() && !noindex {
                            extract_var_bounds(clauses, *vv)
                        } else {
                            None
                        }
                    } else {
                        None
                    };

                    let (choice, est) = if let (Some(aid), Term::Const(qv)) = (aid_opt, v) {
                        if !noindex {
                            if let Some(k) = query_val_to_key16(qv) {
                                let est = est_attr_eq(manifest, aid, &k);
                                if e_bound {
                                    (IndexChoice::EavPoint, 1)
                                } else {
                                    (IndexChoice::AveExact, est)
                                }
                            } else if e_bound {
                                (IndexChoice::EavPoint, 1)
                            } else {
                                (IndexChoice::AveAttr, est_attr_total(manifest, aid))
                            }
                        } else if e_bound {
                            (IndexChoice::EavPoint, 1)
                        } else {
                            (IndexChoice::FullScan, manifest.eav.total_assert_est().max(10))
                        }
                    } else if e_bound && aid_opt.is_some() {
                        let e_est = if let Term::Const(QueryVal::UInt(eid)) = e {
                            manifest.eav.estimate_entity(*eid, aid_opt).max(1)
                        } else if let Term::Const(QueryVal::Int(eid)) = e {
                            manifest.eav.estimate_entity((*eid).max(0) as u64, aid_opt).max(1)
                        } else {
                            2
                        };
                        (IndexChoice::EavPoint, e_est)
                    } else if v_bound && is_ref {
                        let v_est = if let Term::Const(QueryVal::UInt(vr)) = v {
                            manifest.vae.estimate_ref(*vr, aid_opt).max(1)
                        } else {
                            4
                        };
                        (IndexChoice::VaeRef, v_est)
                    } else if let (Some(aid), Some(rh)) = (aid_opt, &range_hint) {
                        let est = est_attr_range(manifest, aid, &rh.lo_k, &rh.hi_k).max(2);
                        (IndexChoice::AveRange, est)
                    } else if aid_opt.is_some() && v_bound && !noindex {
                        let aid = aid_opt.unwrap();
                        let est = manifest
                            .sketches
                            .get(&aid)
                            .map(|sk| sk.estimate_eq_v().max(2))
                            .unwrap_or_else(|| (est_attr_total(manifest, aid) / 8).max(2));
                        (IndexChoice::AveExact, est)
                    } else if e_bound {
                        (IndexChoice::EavEntity, 8)
                    } else if let Some(aid) = aid_opt {
                        if !noindex {
                            let est = est_attr_total(manifest, aid).max(4);
                            (IndexChoice::AveAttr, est)
                        } else {
                            (IndexChoice::FullScan, manifest.eav.total_assert_est().max(10))
                        }
                    } else {
                        (IndexChoice::FullScan, manifest.eav.total_assert_est().max(16))
                    };

                    if est < best_cost {
                        best_cost = est;
                        best_idx = Some(idx);
                        best_choice = choice;
                        best_range = range_hint;
                    }
                }
            }
        }

        let pick = best_idx.unwrap_or(0);
        used[pick] = true;
        let mut new_vars = Vec::new();
        collect_clause_vars(&clauses[pick], &mut new_vars);
        for v in new_vars {
            bound.insert(v);
        }
        steps.push(PlannedStep {
            clause_idx: pick,
            index_choice: best_choice,
            ave_range: best_range,
            est_cost: best_cost,
        });
    }

    QueryPlan { steps }
}
