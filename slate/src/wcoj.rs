use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use strata::val64::{Val64, decode_i48, val_tag, ValTag};
use crate::collation::{cmp_val64_exact, max_key16, val64_to_key16, zero_key16};
use crate::db::SlateError;
use crate::planner::query_val_to_key16;
use crate::query::{DbView, Relation, vals_equal_with_const};
use crate::query_ast::{AttrSpec, Term, Var, WhereClause};
use crate::storage::Storage;

/// Total order on canonical `u64` raw `Val64` values inside WCOJ tries.
#[inline]
fn cmp_wcoj_raw<S: Storage>(view: &DbView<'_, S>, a: u64, b: u64) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let va = Val64 { raw: a };
    let vb = Val64 { raw: b };
    if matches!(val_tag(va), ValTag::I48) && matches!(val_tag(vb), ValTag::I48) {
        return decode_i48(va).cmp(&decode_i48(vb));
    }
    let ka = val64_to_key16(&view.store.arena, 0, va);
    let kb = val64_to_key16(&view.store.arena, 0, vb);
    cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb).cmp(&0)
}

/// 1-level or 2-level compressed sorted trie for a single Datalog Pattern clause.
enum TrieData {
    /// 1 distinct variable at variable index `v0`.
    OneLevel {
        v0: usize,
        keys: Vec<u64>,
    },
    /// 2 distinct variables `(v0, v1)` ordered such that `v0 < v1` in the global WCOJ var order.
    TwoLevel {
        v0: usize,
        v1: usize,
        l0_keys: Vec<u64>,
        l0_offs: Vec<usize>, // len == l0_keys.len() + 1
        l1_keys: Vec<u64>,
    },
}

/// Find whether a subset of pattern clauses in a query forms a true cyclic 2-core
/// suitable for Leapfrog Triejoin (WCOJ).
/// Returns `(selected_clause_indices, var_order)` if detected.
pub fn detect_wcoj_cycle<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
) -> Option<(Vec<usize>, Vec<Var>)> {
    // 1. Collect all indexable pattern clauses and identify binary edge clauses (2 distinct vars).
    struct PatInfo {
        idx: usize,
        vars: Vec<Var>,
    }
    let mut pats = Vec::new();
    for (idx, c) in clauses.iter().enumerate() {
        if let WhereClause::Pattern { e, a, v } = c {
            if matches!(e, Term::Wildcard) || matches!(v, Term::Wildcard) {
                continue;
            }
            let aid = match a {
                AttrSpec::Id(id) => Some(*id),
                AttrSpec::Name(nm) => view.store.syms.lookup(nm.as_bytes()),
                AttrSpec::Var(_) => None,
            };
            let Some(aid) = aid else { continue; };
            if view.schema.get(aid).noindex {
                continue;
            }
            let mut vars = Vec::new();
            if let Term::Var(ev) = e {
                vars.push(*ev);
            }
            if let Term::Var(vv) = v {
                if !vars.contains(vv) {
                    vars.push(*vv);
                }
            }
            if !vars.is_empty() {
                pats.push(PatInfo { idx, vars });
            }
        }
    }

    // 2. Iteratively peel variables with binary-edge degree < 2 (2-core decomposition).
    // Only binary clauses (vars.len() == 2) form edges in the join graph; unary clauses
    // cannot close a cycle.
    let mut active_bin: Vec<bool> = pats.iter().map(|p| p.vars.len() == 2).collect();
    loop {
        let mut deg: HashMap<Var, usize> = HashMap::new();
        for (pi, p) in pats.iter().enumerate() {
            if active_bin[pi] {
                for &v in &p.vars {
                    *deg.entry(v).or_insert(0) += 1;
                }
            }
        }
        let mut changed = false;
        for (pi, p) in pats.iter().enumerate() {
            if active_bin[pi] && p.vars.iter().any(|v| deg.get(v).copied().unwrap_or(0) < 2) {
                active_bin[pi] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut core_vars: HashSet<Var> = HashSet::new();
    let mut cycle_clauses = Vec::new();
    let mut var_deg: HashMap<Var, usize> = HashMap::new();
    for (pi, p) in pats.iter().enumerate() {
        if active_bin[pi] {
            cycle_clauses.push(p.idx);
            for &v in &p.vars {
                core_vars.insert(v);
                *var_deg.entry(v).or_insert(0) += 1;
            }
        }
    }
    if cycle_clauses.len() < 3 || core_vars.len() < 3 {
        return None;
    }

    // Also include unary filter clauses whose single variable is in `core_vars` so WCOJ
    // pushes selective filters straight into the Leapfrog intersection.
    for p in &pats {
        if p.vars.len() == 1 && core_vars.contains(&p.vars[0]) {
            cycle_clauses.push(p.idx);
            *var_deg.entry(p.vars[0]).or_insert(0) += 1;
        }
    }
    cycle_clauses.sort_unstable();

    let mut var_order: Vec<Var> = core_vars.into_iter().collect();
    var_order.sort_by(|a, b| {
        let da = var_deg.get(a).copied().unwrap_or(0);
        let db = var_deg.get(b).copied().unwrap_or(0);
        db.cmp(&da).then_with(|| a.0.cmp(&b.0))
    });

    Some((cycle_clauses, var_order))
}

fn build_pattern_trie<S: Storage>(
    view: &DbView<'_, S>,
    clause: &WhereClause,
    var_pos: &HashMap<Var, usize>,
) -> Result<Option<TrieData>, SlateError> {
    let WhereClause::Pattern { e, a, v } = clause else {
        return Ok(None);
    };
    let aid = match a {
        AttrSpec::Id(id) => *id,
        AttrSpec::Name(nm) => match view.store.syms.lookup(nm.as_bytes()) {
            Some(id) => id,
            None => return Ok(None),
        },
        AttrSpec::Var(_) => return Ok(None),
    };

    // Collect raw (e_raw, v_raw) pairs matching any constant constraint on e or v.
    let mut pairs: Vec<(u64, u64)> = Vec::new();
    match (e, v) {
        (Term::Const(ec), Term::Const(vc)) => {
            let Some(eid) = (match ec {
                crate::query_ast::QueryVal::UInt(u) => Some(*u),
                crate::query_ast::QueryVal::Int(i) if *i >= 0 => Some(*i as u64),
                _ => None,
            }) else {
                return Ok(None);
            };
            view.visit_eav(eid, Some(aid), |ee, _aa, vv| {
                if vals_equal_with_const(view, vv, vc).unwrap_or(false) {
                    if let Some(er) = view.encode_eid_raw(ee) {
                        pairs.push((er, vv));
                    }
                }
                true
            })?;
        }
        (Term::Const(ec), Term::Var(_)) => {
            let Some(eid) = (match ec {
                crate::query_ast::QueryVal::UInt(u) => Some(*u),
                crate::query_ast::QueryVal::Int(i) if *i >= 0 => Some(*i as u64),
                _ => None,
            }) else {
                return Ok(None);
            };
            view.visit_eav(eid, Some(aid), |ee, _aa, vv| {
                if let Some(er) = view.encode_eid_raw(ee) {
                    pairs.push((er, vv));
                }
                true
            })?;
        }
        (Term::Var(_), Term::Const(vc)) => {
            if let Some(k) = query_val_to_key16(vc) {
                view.visit_ave_range(aid, &k, &k, |_aa, _kk, ee, vv| {
                    if vals_equal_with_const(view, vv, vc).unwrap_or(false) {
                        if let Some(er) = view.encode_eid_raw(ee) {
                            pairs.push((er, vv));
                        }
                    }
                    true
                })?;
            } else {
                let lo = zero_key16(0);
                let hi = max_key16(255);
                view.visit_ave_range(aid, &lo, &hi, |_aa, _kk, ee, vv| {
                    if vals_equal_with_const(view, vv, vc).unwrap_or(false) {
                        if let Some(er) = view.encode_eid_raw(ee) {
                            pairs.push((er, vv));
                        }
                    }
                    true
                })?;
            }
        }
        (Term::Var(_), Term::Var(_)) => {
            view.visit_ave_attr(aid, |_aa, _kk, ee, vv| {
                if let Some(er) = view.encode_eid_raw(ee) {
                    pairs.push((er, vv));
                }
                true
            })?;
        }
        _ => return Ok(None),
    }

    match (e, v) {
        (Term::Var(ev), Term::Var(vv)) => {
            let pe = var_pos[ev];
            let pv = var_pos[vv];
            if pe == pv {
                // Self-loop: e == v
                let mut keys: Vec<u64> = pairs
                    .into_iter()
                    .filter_map(|(er, vr)| if er == vr { Some(er) } else { None })
                    .collect();
                keys.sort_by(|a, b| cmp_wcoj_raw(view, *a, *b));
                keys.dedup();
                if keys.is_empty() {
                    return Ok(None);
                }
                Ok(Some(TrieData::OneLevel { v0: pe, keys }))
            } else {
                let swap = pv < pe;
                let (v0, v1) = if swap { (pv, pe) } else { (pe, pv) };
                if swap {
                    for p in &mut pairs {
                        *p = (p.1, p.0);
                    }
                }
                pairs.sort_by(|a, b| {
                    cmp_wcoj_raw(view, a.0, b.0).then_with(|| cmp_wcoj_raw(view, a.1, b.1))
                });
                pairs.dedup();
                if pairs.is_empty() {
                    return Ok(None);
                }
                let mut l0_keys = Vec::new();
                let mut l0_offs = Vec::new();
                let mut l1_keys = Vec::with_capacity(pairs.len());
                let mut cur_k0 = pairs[0].0;
                l0_keys.push(cur_k0);
                l0_offs.push(0usize);
                for (k0, k1) in pairs {
                    if k0 != cur_k0 {
                        l0_offs.push(l1_keys.len());
                        l0_keys.push(k0);
                        cur_k0 = k0;
                    }
                    l1_keys.push(k1);
                }
                l0_offs.push(l1_keys.len());
                Ok(Some(TrieData::TwoLevel {
                    v0,
                    v1,
                    l0_keys,
                    l0_offs,
                    l1_keys,
                }))
            }
        }
        (Term::Var(ev), Term::Const(_)) => {
            let pe = var_pos[ev];
            let mut keys: Vec<u64> = pairs.into_iter().map(|(er, _)| er).collect();
            keys.sort_by(|a, b| cmp_wcoj_raw(view, *a, *b));
            keys.dedup();
            if keys.is_empty() {
                return Ok(None);
            }
            Ok(Some(TrieData::OneLevel { v0: pe, keys }))
        }
        (Term::Const(_), Term::Var(vv)) => {
            let pv = var_pos[vv];
            let mut keys: Vec<u64> = pairs.into_iter().map(|(_, vr)| vr).collect();
            keys.sort_by(|a, b| cmp_wcoj_raw(view, *a, *b));
            keys.dedup();
            if keys.is_empty() {
                return Ok(None);
            }
            Ok(Some(TrieData::OneLevel { v0: pv, keys }))
        }
        _ => Ok(None),
    }
}

/// Galloping (exponential + binary) search in sorted `slice` for first index with key >= `target`.
#[inline]
fn gallop_seek<S: Storage>(view: &DbView<'_, S>, slice: &[u64], start: usize, target: u64) -> usize {
    let n = slice.len();
    if start >= n {
        return n;
    }
    if cmp_wcoj_raw(view, slice[start], target) != Ordering::Less {
        return start;
    }
    let mut step = 1usize;
    let mut lo = start;
    let mut hi = start + step;
    while hi < n && cmp_wcoj_raw(view, slice[hi], target) == Ordering::Less {
        lo = hi;
        step <<= 1;
        hi = start + step;
    }
    if hi > n {
        hi = n;
    }
    // Binary search in (lo..hi]
    let mut l = lo + 1;
    let mut r = hi;
    while l < r {
        let mid = l + ((r - l) >> 1);
        if cmp_wcoj_raw(view, slice[mid], target) == Ordering::Less {
            l = mid + 1;
        } else {
            r = mid;
        }
    }
    l
}

/// Active iterator state at current WCOJ depth.
struct ActiveIter<'a> {
    trie_idx: usize,
    slice: &'a [u64],
    pos: usize,
    is_l0_of_two_level: bool,
}

/// Execute Leapfrog Triejoin (WCOJ) on `cycle_clauses` using global variable order `var_order`.
pub fn eval_wcoj_component<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    cycle_clauses: &[usize],
    var_order: &[Var],
) -> Result<Relation, SlateError> {
    let n_vars = var_order.len();
    let mut var_pos = HashMap::with_capacity(n_vars);
    for (i, &v) in var_order.iter().enumerate() {
        var_pos.insert(v, i);
    }

    let mut tries = Vec::with_capacity(cycle_clauses.len());
    for &c_idx in cycle_clauses {
        match build_pattern_trie(view, &clauses[c_idx], &var_pos)? {
            Some(t) => tries.push(t),
            None => return Ok(Relation::empty(var_order.to_vec())),
        }
    }

    // Group tries by which depth they participate in:
    // - `l0_tries[d]`: tries whose first variable is `d`
    // - `l1_tries[d]`: 2-level tries whose second variable is `d` (opened at `v0` when `v0` matched)
    let mut l0_at_depth: Vec<Vec<usize>> = vec![Vec::new(); n_vars];
    for (ti, t) in tries.iter().enumerate() {
        match t {
            TrieData::OneLevel { v0, .. } => l0_at_depth[*v0].push(ti),
            TrieData::TwoLevel { v0, .. } => l0_at_depth[*v0].push(ti),
        }
    }

    let mut opened_l1: Vec<Option<(usize, usize)>> = vec![None; tries.len()];
    let mut tuple_buf = vec![0u64; n_vars];
    let mut out_data: Vec<u64> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn leapfrog_recurse<S: Storage>(
        view: &DbView<'_, S>,
        depth: usize,
        n_vars: usize,
        tries: &[TrieData],
        l0_at_depth: &[Vec<usize>],
        opened_l1: &mut [Option<(usize, usize)>],
        tuple_buf: &mut [u64],
        out_data: &mut Vec<u64>,
    ) {
        if depth == n_vars {
            out_data.extend_from_slice(tuple_buf);
            return;
        }

        // Gather all active slices at `depth`:
        // 1) Tries starting at `depth` (OneLevel or TwoLevel l0)
        // 2) TwoLevel tries with v1 == depth whose l0 position was opened above
        let mut iters: Vec<ActiveIter<'_>> = Vec::new();
        for &ti in &l0_at_depth[depth] {
            match &tries[ti] {
                TrieData::OneLevel { keys, .. } => {
                    if keys.is_empty() { return; }
                    iters.push(ActiveIter {
                        trie_idx: ti,
                        slice: keys.as_slice(),
                        pos: 0,
                        is_l0_of_two_level: false,
                    });
                }
                TrieData::TwoLevel { l0_keys, .. } => {
                    if l0_keys.is_empty() { return; }
                    iters.push(ActiveIter {
                        trie_idx: ti,
                        slice: l0_keys.as_slice(),
                        pos: 0,
                        is_l0_of_two_level: true,
                    });
                }
            }
        }
        for (ti, t) in tries.iter().enumerate() {
            if let TrieData::TwoLevel { v1, l1_keys, .. } = t {
                if *v1 == depth {
                    let Some((s, e)) = opened_l1[ti] else { return; };
                    let _ = (s, e);
                    let sl = &l1_keys[s..e];
                    if sl.is_empty() { return; }
                    iters.push(ActiveIter {
                        trie_idx: ti,
                        slice: sl,
                        pos: 0,
                        is_l0_of_two_level: false,
                    });
                }
            }
        }

        if iters.is_empty() {
            return;
        }

        if iters.len() == 1 {
            let ti = iters[0].trie_idx;
            let is_two = iters[0].is_l0_of_two_level;
            let slice = iters[0].slice;
            for (idx, &val) in slice.iter().enumerate() {
                tuple_buf[depth] = val;
                if is_two {
                    if let TrieData::TwoLevel { l0_offs, .. } = &tries[ti] {
                        opened_l1[ti] = Some((l0_offs[idx], l0_offs[idx + 1]));
                    }
                }
                leapfrog_recurse(view, depth + 1, n_vars, tries, l0_at_depth, opened_l1, tuple_buf, out_data);
                if is_two {
                    opened_l1[ti] = None;
                }
            }
            return;
        }

        // Standard Leapfrog Join over `iters.len() >= 2` sorted slices:
        // Sort initial iterators by their first key so `iters[0]` has min and `iters[k-1]` has max.
        iters.sort_by(|a, b| cmp_wcoj_raw(view, a.slice[a.pos], b.slice[b.pos]));
        let k = iters.len();
        let mut p = 0usize;
        let mut max_key = iters[k - 1].slice[iters[k - 1].pos];

        loop {
            let cur_key = iters[p].slice[iters[p].pos];
            if cur_key == max_key || cmp_wcoj_raw(view, cur_key, max_key) == Ordering::Equal {
                // Match! Emit `cur_key`, open any 2-level child slices at `cur_pos`, recurse.
                tuple_buf[depth] = cur_key;
                for it in &iters {
                    if it.is_l0_of_two_level {
                        if let TrieData::TwoLevel { l0_offs, .. } = &tries[it.trie_idx] {
                            opened_l1[it.trie_idx] = Some((l0_offs[it.pos], l0_offs[it.pos + 1]));
                        }
                    }
                }
                leapfrog_recurse(view, depth + 1, n_vars, tries, l0_at_depth, opened_l1, tuple_buf, out_data);
                for it in &iters {
                    if it.is_l0_of_two_level {
                        opened_l1[it.trie_idx] = None;
                    }
                }
                iters[p].pos += 1;
                if iters[p].pos >= iters[p].slice.len() {
                    break;
                }
                max_key = iters[p].slice[iters[p].pos];
                p = (p + 1) % k;
            } else {
                let next_pos = gallop_seek(view, iters[p].slice, iters[p].pos, max_key);
                if next_pos >= iters[p].slice.len() {
                    break;
                }
                iters[p].pos = next_pos;
                max_key = iters[p].slice[next_pos];
                p = (p + 1) % k;
            }
        }
    }

    leapfrog_recurse(
        view,
        0,
        n_vars,
        &tries,
        &l0_at_depth,
        &mut opened_l1,
        &mut tuple_buf,
        &mut out_data,
    );

    Ok(Relation::from_parts(var_order.to_vec(), out_data, true))
}
