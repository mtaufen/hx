use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use strata::node::{header_kind, header_len, read_bytes_from_arena, resolve_rel_addr};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    I48_MAX, I48_MIN, KIND_RECORD, KIND_SLICE_VIEW, KIND_STR, KIND_VEC, Val64, ValTag,
    decode_i48, decode_inline_bytes, decode_ref44, encode_i48, val_tag,
};
use crate::arena_log::{export_val_from_db, import_val_to_db};
use crate::block::{AveEntry, EavEntry, VaeEntry};
use crate::collation::{
    CollationKey16, cmp_val64_exact, max_key16, val64_to_key16, zero_key16,
};
use crate::db::{SlateDb, SlateError, SlateSnapshot, TxPrimitive, encode_tx_primitive};
use crate::lsm::{BlockCache, Manifest};
use crate::planner::{
    AveRangeHint, IndexChoice, QueryPlan, collect_clause_vars, plan_clauses, query_val_to_key16,
};
use crate::query_ast::{
    AttrSpec, Bind, FindExpr, FindSpec, OrderBy, OrderDir, PredOp, Query, QueryVal, Term, Var,
    WhereClause,
};
use crate::rules::{DerivedRelMap, evaluate_rules};
use crate::schema::SchemaRegistry;
use crate::storage::Storage;

pub struct DbView<'a, S: Storage> {
    pub manifest: &'a Manifest,
    pub store: &'a StrataStore,
    pub schema: &'a SchemaRegistry,
    pub storage: &'a S,
    pub cache: &'a RefCell<BlockCache>,
}

impl<'a, S: Storage> DbView<'a, S> {
    pub fn from_db(db: &'a SlateDb<S>) -> Self {
        Self {
            manifest: &db.manifest,
            store: &db.store,
            schema: &db.schema,
            storage: &db.storage,
            cache: &db.cache,
        }
    }

    pub fn scan_eav(&self, e: u64, a_opt: Option<u32>) -> Result<Vec<EavEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.eav.scan_entity(e, a_opt, self.storage, &mut cache)?)
    }

    pub fn scan_all_eav(&self) -> Result<Vec<EavEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.eav.scan_all_live(self.storage, &mut cache)?)
    }

    pub fn scan_ave_range(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        hi_k: &CollationKey16,
    ) -> Result<Vec<AveEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.ave.scan_range(a, lo_k, 0, hi_k, u64::MAX, self.storage, &mut cache)?)
    }

    pub fn scan_ave_attr(&self, a: u32) -> Result<Vec<AveEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.ave.scan_attr(a, self.storage, &mut cache)?)
    }

    pub fn scan_vae(&self, v_ref: u64, a_opt: Option<u32>) -> Result<Vec<VaeEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.vae.scan_ref(v_ref, a_opt, self.storage, &mut cache)?)
    }

    pub fn encode_eid_raw(&self, eid: u64) -> Option<u64> {
        if eid <= I48_MAX as u64 {
            Some(encode_i48(eid as i64).raw)
        } else {
            None
        }
    }

    pub fn decode_eid_raw(&self, raw: u64) -> Option<u64> {
        let v = Val64 { raw };
        match val_tag(v) {
            ValTag::I48 => {
                let i = decode_i48(v);
                if i >= 0 { Some(i as u64) } else { None }
            }
            ValTag::Ref44 => {
                let r = StrataRef { slot_base: 0, val: v };
                self.store.read_i64(r).and_then(|x| if x >= 0 { Some(x as u64) } else { None })
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Relation {
    pub vars: Vec<Var>,
    pub rows: Vec<Vec<u64>>,
}

impl Relation {
    pub fn unit() -> Self {
        Self { vars: Vec::new(), rows: vec![Vec::new()] }
    }

    pub fn empty(vars: Vec<Var>) -> Self {
        Self { vars, rows: Vec::new() }
    }

    pub fn var_index(&self, v: Var) -> Option<usize> {
        self.vars.iter().position(|x| *x == v)
    }
}

#[derive(Default)]
pub struct QueryScratch {
    pub buckets: HashMap<u64, Vec<usize>>,
    pub temp_store: Option<StrataStore>,
}

impl QueryScratch {
    pub fn new() -> Self {
        Self {
            buckets: HashMap::new(),
            temp_store: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PreparedQuery {
    pub query: Query,
    pub plan: QueryPlan,
}

impl<S: Storage> SlateDb<S> {
    pub fn prepare(&self, query: &Query) -> PreparedQuery {
        let view = DbView::from_db(self);
        let plan = plan_clauses(&query.where_clauses, &HashSet::new(), view.manifest, view.store, view.schema);
        PreparedQuery {
            query: query.clone(),
            plan,
        }
    }

    pub fn query(
        &self,
        query: &Query,
        binds: &[Bind],
    ) -> Result<(StrataStore, StrataRef), SlateError> {
        let mut scratch = QueryScratch::new();
        let prep = self.prepare(query);
        prep.execute(self, binds, &mut scratch)
    }
}

impl SlateSnapshot {
    pub fn query<S: Storage>(
        &self,
        storage: &S,
        query: &Query,
        binds: &[Bind],
    ) -> Result<(StrataStore, StrataRef), SlateError> {
        let cache = RefCell::new(BlockCache::new());
        let view = DbView {
            manifest: &self.manifest,
            store: &self.store,
            schema: &self.schema,
            storage,
            cache: &cache,
        };
        let mut scratch = QueryScratch::new();
        let plan = plan_clauses(&query.where_clauses, &HashSet::new(), view.manifest, view.store, view.schema);
        execute_with_view(&view, query, &plan, binds, &mut scratch)
    }
}

impl PreparedQuery {
    pub fn execute<S: Storage>(
        &self,
        db: &SlateDb<S>,
        binds: &[Bind],
        scratch: &mut QueryScratch,
    ) -> Result<(StrataStore, StrataRef), SlateError> {
        let view = DbView::from_db(db);
        execute_with_view(&view, &self.query, &self.plan, binds, scratch)
    }
}

fn resolve_query_val<S: Storage>(
    _view: &DbView<'_, S>,
    qv: &QueryVal,
    temp_store: &mut StrataStore,
) -> Result<(StrataStore, Val64, bool), SlateError> {
    // Returns (use_temp_or_db_store, val64, is_in_temp)
    match qv {
        QueryVal::Nil => Ok((StrataStore::new(), strata::val64::val_nil(), false)),
        QueryVal::Bool(b) => Ok((StrataStore::new(), strata::val64::val_bool(*b), false)),
        QueryVal::Int(i) if *i >= I48_MIN && *i <= I48_MAX => {
            Ok((StrataStore::new(), encode_i48(*i), false))
        }
        QueryVal::UInt(u) if *u <= I48_MAX as u64 => {
            Ok((StrataStore::new(), encode_i48(*u as i64), false))
        }
        QueryVal::Float(f) => {
            Ok((StrataStore::new(), strata::val64::canonicalize_f64_bits(f.to_bits()), false))
        }
        QueryVal::Raw(w) => Ok((StrataStore::new(), Val64 { raw: *w }, false)),
        QueryVal::Int(i) => {
            let v = encode_tx_primitive(temp_store, TxPrimitive::Int(*i))?;
            Ok((StrataStore::new(), v, true))
        }
        QueryVal::UInt(u) => {
            let v = encode_tx_primitive(temp_store, TxPrimitive::UInt(*u))?;
            Ok((StrataStore::new(), v, true))
        }
        QueryVal::Str(s) => {
            let v = encode_tx_primitive(temp_store, TxPrimitive::Str(s.clone()))?;
            Ok((StrataStore::new(), v, true))
        }
        QueryVal::Bin(b) => {
            let v = encode_tx_primitive(temp_store, TxPrimitive::Bin(b.clone()))?;
            Ok((StrataStore::new(), v, true))
        }
    }
}

/// Encode a `QueryVal` directly into a temporary query `StrataStore` and return its `Val64`
/// (or if `Raw`, resolves against `view.store`).
fn encode_qv_into_scratch<S: Storage>(
    _view: &DbView<'_, S>,
    qv: &QueryVal,
    q_store: &mut StrataStore,
) -> Result<(Val64, bool), SlateError> {
    match qv {
        QueryVal::Nil => Ok((strata::val64::val_nil(), false)),
        QueryVal::Bool(b) => Ok((strata::val64::val_bool(*b), false)),
        QueryVal::Int(i) if *i >= I48_MIN && *i <= I48_MAX => Ok((encode_i48(*i), false)),
        QueryVal::UInt(u) if *u <= I48_MAX as u64 => Ok((encode_i48(*u as i64), false)),
        QueryVal::Float(f) => Ok((strata::val64::canonicalize_f64_bits(f.to_bits()), false)),
        QueryVal::Raw(w) => Ok((Val64 { raw: *w }, false)),
        QueryVal::Int(i) => Ok((encode_tx_primitive(q_store, TxPrimitive::Int(*i))?, true)),
        QueryVal::UInt(u) => Ok((encode_tx_primitive(q_store, TxPrimitive::UInt(*u))?, true)),
        QueryVal::Str(s) => Ok((encode_tx_primitive(q_store, TxPrimitive::Str(s.clone()))?, true)),
        QueryVal::Bin(b) => Ok((encode_tx_primitive(q_store, TxPrimitive::Bin(b.clone()))?, true)),
    }
}

struct PreEncodedConst {
    val: Val64,
    key16: CollationKey16,
    str_or_bin: Option<(u8, Vec<u8>)>,
    tmp: Option<StrataStore>,
}

impl PreEncodedConst {
    fn new<S: Storage>(view: &DbView<'_, S>, qv: &QueryVal) -> Result<Self, SlateError> {
        if let QueryVal::Raw(w) = qv {
            let val = Val64 { raw: *w };
            let key16 = val64_to_key16(&view.store.arena, 0, val);
            let str_or_bin = read_str_or_bin(&view.store.arena, val);
            return Ok(Self { val, key16, str_or_bin, tmp: None });
        }
        let mut tmp = StrataStore::new();
        let (val, in_tmp) = encode_qv_into_scratch(view, qv, &mut tmp)?;
        if in_tmp {
            let key16 = val64_to_key16(&tmp.arena, 0, val);
            let str_or_bin = read_str_or_bin(&tmp.arena, val);
            Ok(Self { val, key16, str_or_bin, tmp: Some(tmp) })
        } else {
            let key16 = val64_to_key16(&view.store.arena, 0, val);
            let str_or_bin = read_str_or_bin(&view.store.arena, val);
            Ok(Self { val, key16, str_or_bin, tmp: None })
        }
    }

    #[inline]
    fn matches_db(&self, db_arena: &strata::arena::Arena, db_raw: u64) -> bool {
        if db_raw == self.val.raw && self.tmp.is_none() {
            return true;
        }
        let va = Val64 { raw: db_raw };
        let ka = val64_to_key16(db_arena, 0, va);
        if crate::collation::cmp_key16(&ka, &self.key16) != 0 {
            return false;
        }
        if let Some((kb_t, ref bb)) = self.str_or_bin {
            if let Some((ka_t, ba)) = read_str_or_bin(db_arena, va) {
                return ka_t == kb_t && ba == *bb;
            }
            return false;
        }
        let arena_b = self.tmp.as_ref().map(|t| &t.arena).unwrap_or(db_arena);
        cmp_val64_exact(db_arena, 0, va, &ka, 0, self.val, &self.key16) == 0
            && arena_b_cmp_ok_fast(db_arena, va, &ka, arena_b, self.val, &self.key16)
    }

    #[inline]
    fn cmp_db(&self, db_arena: &strata::arena::Arena, db_raw: u64) -> i8 {
        let va = Val64 { raw: db_raw };
        let ka = val64_to_key16(db_arena, 0, va);
        let c16 = crate::collation::cmp_key16(&ka, &self.key16);
        if c16 != 0 {
            return c16;
        }
        if let Some((_, ref bb)) = self.str_or_bin {
            if let Some((_, ba)) = read_str_or_bin(db_arena, va) {
                return match ba.cmp(bb) {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Greater => 1,
                    std::cmp::Ordering::Equal => 0,
                };
            }
        }
        cmp_val64_exact(db_arena, 0, va, &ka, 0, self.val, &self.key16)
    }
}

fn arena_b_cmp_ok_fast(
    arena_a: &strata::arena::Arena,
    va: Val64,
    ka: &CollationKey16,
    arena_b: &strata::arena::Arena,
    vb: Val64,
    kb: &CollationKey16,
) -> bool {
    if val_tag(va) != ValTag::Ref44 || val_tag(vb) != ValTag::Ref44 {
        return cmp_val64_exact(arena_a, 0, va, ka, 0, vb, kb) == 0;
    }
    let sa = read_str_or_bin(arena_a, va);
    let sb = read_str_or_bin(arena_b, vb);
    if let (Some((ka_t, ba)), Some((kb_t, bb))) = (sa, sb) {
        return ka_t == kb_t && ba == bb;
    }
    false
}

fn vals_equal_with_const<S: Storage>(
    view: &DbView<'_, S>,
    db_raw: u64,
    qv: &QueryVal,
) -> Result<bool, SlateError> {
    let pre = PreEncodedConst::new(view, qv)?;
    Ok(pre.matches_db(&view.store.arena, db_raw))
}

fn read_str_or_bin(arena: &strata::arena::Arena, v: Val64) -> Option<(u8, Vec<u8>)> {
    match val_tag(v) {
        ValTag::InlineStr => {
            let mut buf = [0u8; 6];
            let n = decode_inline_bytes(v, &mut buf);
            Some((KIND_STR, buf[..n].to_vec()))
        }
        ValTag::InlineBin => {
            let mut buf = [0u8; 6];
            let n = decode_inline_bytes(v, &mut buf);
            Some((strata::val64::KIND_BIN, buf[..n].to_vec()))
        }
        ValTag::Ref44 => {
            let (k, rel) = decode_ref44(v);
            if k != KIND_STR && k != strata::val64::KIND_BIN {
                return None;
            }
            let addr = resolve_rel_addr(0, rel, arena.len(), false)?;
            let byte_len = header_len(arena.read_word(addr)) as usize;
            let data = read_bytes_from_arena(arena, addr + 1, byte_len);
            Some((k, data))
        }
        _ => None,
    }
}

fn cmp_db_vs_qv<S: Storage>(
    view: &DbView<'_, S>,
    db_raw: u64,
    qv: &QueryVal,
) -> Result<i8, SlateError> {
    if let QueryVal::Raw(w) = qv {
        let va = Val64 { raw: db_raw };
        let vb = Val64 { raw: *w };
        let ka = val64_to_key16(&view.store.arena, 0, va);
        let kb = val64_to_key16(&view.store.arena, 0, vb);
        return Ok(cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb));
    }
    let mut tmp = StrataStore::new();
    let (cv, in_tmp) = encode_qv_into_scratch(view, qv, &mut tmp)?;
    let va = Val64 { raw: db_raw };
    let ka = val64_to_key16(&view.store.arena, 0, va);
    let (arena_b, kb) = if in_tmp {
        (&tmp.arena, val64_to_key16(&tmp.arena, 0, cv))
    } else {
        (&view.store.arena, val64_to_key16(&view.store.arena, 0, cv))
    };
    let c16 = crate::collation::cmp_key16(&ka, &kb);
    if c16 != 0 {
        return Ok(c16);
    }
    if let (Some((_, ba)), Some((_, bb))) = (
        read_str_or_bin(&view.store.arena, va),
        read_str_or_bin(arena_b, cv),
    ) {
        return Ok(match ba.cmp(&bb) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Greater => 1,
            std::cmp::Ordering::Equal => 0,
        });
    }
    Ok(cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, cv, &kb))
}

fn read_db_str(store: &StrataStore, raw: u64) -> Option<String> {
    let v = Val64 { raw };
    let r = StrataRef { slot_base: 0, val: v };
    let bytes = store.read_bytes(r)?;
    String::from_utf8(bytes).ok()
}

fn build_initial_relation<S: Storage>(
    view: &DbView<'_, S>,
    binds: &[Bind],
    bind_store: &mut StrataStore,
) -> Result<Relation, SlateError> {
    let mut rel = Relation::unit();
    for b in binds {
        match b {
            Bind::Scalar(var, qv) => {
                let (val, in_tmp) = encode_qv_into_scratch(view, qv, bind_store)?;
                // Note: if in_tmp, we encode strings/bins into view-compatible or query-local representation.
                // To unify cleanly with DB values, intern/import into bind_store if needed, OR keep raw if inline.
                let _ = in_tmp;
                if let Some(col) = rel.var_index(*var) {
                    rel.rows.retain(|r| r[col] == val.raw);
                } else {
                    rel.vars.push(*var);
                    for row in &mut rel.rows {
                        row.push(val.raw);
                    }
                }
            }
            Bind::Coll(var, vals) => {
                let mut enc = Vec::with_capacity(vals.len());
                for qv in vals {
                    let (v, _) = encode_qv_into_scratch(view, qv, bind_store)?;
                    enc.push(v.raw);
                }
                if let Some(col) = rel.var_index(*var) {
                    rel.rows.retain(|r| enc.contains(&r[col]));
                } else {
                    rel.vars.push(*var);
                    let mut next_rows = Vec::with_capacity(rel.rows.len() * enc.len().max(1));
                    for row in &rel.rows {
                        for &val in &enc {
                            let mut nr = row.clone();
                            nr.push(val);
                            next_rows.push(nr);
                        }
                    }
                    rel.rows = next_rows;
                }
            }
            Bind::Rel(vars, tuples) => {
                let mut sub = Relation::empty(vars.clone());
                for tup in tuples {
                    if tup.len() != vars.len() {
                        return Err(SlateError::InvalidQuery("Bind::Rel tuple width mismatch".into()));
                    }
                    let mut row = Vec::with_capacity(vars.len());
                    for qv in tup {
                        let (v, _) = encode_qv_into_scratch(view, qv, bind_store)?;
                        row.push(v.raw);
                    }
                    sub.rows.push(row);
                }
                rel = hash_join(view, rel, sub, &mut HashMap::new());
            }
            Bind::Strata(var, _sref) => {
                let _ = var;
                // Handled if needed for passing external StrataRef vectors
                return Err(SlateError::InvalidQuery("Bind::Strata not yet bound".into()));
            }
        }
    }
    Ok(rel)
}

fn subst_term(t: &Term, scalars: &HashMap<Var, QueryVal>) -> Term {
    match t {
        Term::Var(v) => match scalars.get(v) {
            Some(qv) => Term::Const(qv.clone()),
            None => Term::Var(*v),
        },
        other => other.clone(),
    }
}

fn substitute_scalar_clauses(
    clauses: &[WhereClause],
    scalars: &HashMap<Var, QueryVal>,
) -> Vec<WhereClause> {
    if scalars.is_empty() {
        return clauses.to_vec();
    }
    clauses
        .iter()
        .map(|c| match c {
            WhereClause::Pattern { e, a, v } => WhereClause::Pattern {
                e: subst_term(e, scalars),
                a: a.clone(),
                v: subst_term(v, scalars),
            },
            WhereClause::Pred { op, lhs, rhs } => WhereClause::Pred {
                op: *op,
                lhs: subst_term(lhs, scalars),
                rhs: subst_term(rhs, scalars),
            },
            WhereClause::InColl { var, vals } => WhereClause::InColl {
                var: *var,
                vals: vals.clone(),
            },
            WhereClause::Or(br) => WhereClause::Or(
                br.iter().map(|b| substitute_scalar_clauses(b, scalars)).collect(),
            ),
            WhereClause::OrJoin { join_vars, branches } => WhereClause::OrJoin {
                join_vars: join_vars.clone(),
                branches: branches
                    .iter()
                    .map(|b| substitute_scalar_clauses(b, scalars))
                    .collect(),
            },
            WhereClause::Not(inner) => WhereClause::Not(substitute_scalar_clauses(inner, scalars)),
            WhereClause::NotJoin { join_vars, clauses } => WhereClause::NotJoin {
                join_vars: join_vars.clone(),
                clauses: substitute_scalar_clauses(clauses, scalars),
            },
            WhereClause::RuleCall { name, args } => WhereClause::RuleCall {
                name: name.clone(),
                args: args.iter().map(|t| subst_term(t, scalars)).collect(),
            },
        })
        .collect()
}

fn execute_with_view<S: Storage>(
    view: &DbView<'_, S>,
    query: &Query,
    plan: &QueryPlan,
    binds: &[Bind],
    scratch: &mut QueryScratch,
) -> Result<(StrataStore, StrataRef), SlateError> {
    let mut scalar_map: HashMap<Var, QueryVal> = HashMap::new();
    let mut extra_clauses: Vec<WhereClause> = Vec::new();
    let mut rel_binds: Vec<Bind> = Vec::new();
    for b in binds {
        match b {
            Bind::Scalar(v, qv) => {
                scalar_map.insert(*v, qv.clone());
            }
            Bind::Coll(v, vals) => {
                extra_clauses.push(WhereClause::InColl {
                    var: *v,
                    vals: vals.clone(),
                });
            }
            other => rel_binds.push(other.clone()),
        }
    }

    let mut bind_store = StrataStore::new();
    let initial = if rel_binds.is_empty() {
        None
    } else {
        Some(build_initial_relation(view, &rel_binds, &mut bind_store)?)
    };

    let derived = if query.rules.rules.is_empty() {
        HashMap::new()
    } else {
        evaluate_rules(view, &query.rules, scratch)?
    };

    let rel = if extra_clauses.is_empty() && scalar_map.is_empty() {
        eval_planned_clauses(
            view,
            &query.where_clauses,
            plan,
            initial,
            &derived,
            None,
            scratch,
        )?
    } else {
        let mut combined = extra_clauses;
        combined.extend(substitute_scalar_clauses(&query.where_clauses, &scalar_map));
        let bound: HashSet<Var> = initial
            .as_ref()
            .map(|r| r.vars.iter().copied().collect())
            .unwrap_or_default();
        let combined_plan = plan_clauses(&combined, &bound, view.manifest, view.store, view.schema);
        eval_planned_clauses(
            view,
            &combined,
            &combined_plan,
            initial,
            &derived,
            None,
            scratch,
        )?
    };

    project_and_export(view, query, &rel)
}

pub fn eval_clauses_with_rules<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    initial: Option<Relation>,
    derived: &DerivedRelMap,
    delta_override: Option<(usize, &[Vec<u64>])>,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    let bound: HashSet<Var> = initial
        .as_ref()
        .map(|r| r.vars.iter().copied().collect())
        .unwrap_or_default();
    let plan = plan_clauses(clauses, &bound, view.manifest, view.store, view.schema);
    eval_planned_clauses(view, clauses, &plan, initial, derived, delta_override, scratch)
}

pub fn eval_planned_clauses<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    plan: &QueryPlan,
    initial: Option<Relation>,
    derived: &DerivedRelMap,
    delta_override: Option<(usize, &[Vec<u64>])>,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    let mut rel = initial.unwrap_or_else(Relation::unit);
    if rel.rows.is_empty() {
        return Ok(rel);
    }

    for step in &plan.steps {
        if rel.rows.is_empty() {
            break;
        }
        let c_idx = step.clause_idx;
        let clause = &clauses[c_idx];
        match clause {
            WhereClause::Pattern { e, a, v } => {
                rel = eval_pattern_step(
                    view,
                    rel,
                    e,
                    a,
                    v,
                    step.index_choice,
                    step.ave_range.as_ref(),
                    &mut scratch.buckets,
                )?;
            }
            WhereClause::Pred { op, lhs, rhs } => {
                rel = eval_pred_filter(view, rel, *op, lhs, rhs)?;
            }
            WhereClause::InColl { var, vals } => {
                let mut tmp = StrataStore::new();
                let mut enc = Vec::with_capacity(vals.len());
                for qv in vals {
                    let (v, in_tmp) = encode_qv_into_scratch(view, qv, &mut tmp)?;
                    if !in_tmp {
                        enc.push((None, v.raw, qv.clone()));
                    } else {
                        enc.push((Some(v.raw), v.raw, qv.clone()));
                    }
                }
                if let Some(col) = rel.var_index(*var) {
                    rel.rows.retain(|row| {
                        enc.iter().any(|(_, _, qv)| vals_equal_with_const(view, row[col], qv).unwrap_or(false))
                    });
                } else {
                    // Only inline constants can populate raw Val64s cleanly without mutating DB store;
                    // for strings/bins we import into an auxiliary lookup if needed, or match against DB.
                    rel.vars.push(*var);
                    let mut next_rows = Vec::new();
                    for row in &rel.rows {
                        for (opt, raw, _) in &enc {
                            if opt.is_none() {
                                let mut nr = row.clone();
                                nr.push(*raw);
                                next_rows.push(nr);
                            }
                        }
                    }
                    rel.rows = next_rows;
                }
            }
            WhereClause::Or(branches) => {
                rel = eval_or(view, rel, branches, None, derived, scratch)?;
            }
            WhereClause::OrJoin { join_vars, branches } => {
                rel = eval_or(view, rel, branches, Some(join_vars), derived, scratch)?;
            }
            WhereClause::Not(inner) => {
                rel = eval_not(view, rel, inner, None, derived, scratch)?;
            }
            WhereClause::NotJoin { join_vars, clauses: inner } => {
                rel = eval_not(view, rel, inner, Some(join_vars), derived, scratch)?;
            }
            WhereClause::RuleCall { name, args } => {
                let tups_slice: &[Vec<u64>] = match delta_override {
                    Some((oi, slice)) if oi == c_idx => slice,
                    _ => derived.get(name).map(|v| v.as_slice()).unwrap_or(&[]),
                };
                rel = eval_rule_call(view, rel, args, tups_slice, &mut scratch.buckets)?;
            }
        }
    }
    Ok(rel)
}

fn eval_pattern_step<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    e_term: &Term,
    a_spec: &AttrSpec,
    v_term: &Term,
    choice: IndexChoice,
    ave_range: Option<&AveRangeHint>,
    buckets: &mut HashMap<u64, Vec<usize>>,
) -> Result<Relation, SlateError> {
    let e_col = match e_term { Term::Var(ev) => rel.var_index(*ev), _ => None };
    let v_col = match v_term { Term::Var(vv) => rel.var_index(*vv), _ => None };
    let a_col = match a_spec { AttrSpec::Var(av) => rel.var_index(*av), _ => None };

    let fixed_aid: Option<u32> = match a_spec {
        AttrSpec::Id(id) => Some(*id),
        AttrSpec::Name(nm) => match view.store.syms.lookup(nm.as_bytes()) {
            Some(id) => Some(id),
            None => return Ok(Relation::empty(rel.vars)), // attribute never asserted!
        },
        AttrSpec::Var(_) => None,
    };

    // Fast Index-Nested-Loop when `e` is already bound in `rel`!
    if let Some(ec) = e_col {
        return index_nested_loop_e(view, rel, ec, e_term, a_spec, fixed_aid, a_col, v_term, v_col);
    }

    // Fast Index-Nested-Loop when `v` is already bound in `rel` and `a` is known & indexed or ref!
    if let Some(vc) = v_col {
        if let Some(aid) = fixed_aid {
            let sc = view.schema.get(aid);
            if sc.is_ref || !sc.noindex {
                return index_nested_loop_v(view, rel, vc, e_term, aid, sc.is_ref, !sc.noindex);
            }
        }
    }

    // Build candidate relation from single index scan, then hash-join with `rel`
    let mut cand_vars: Vec<Var> = Vec::new();
    let e_var = match e_term { Term::Var(ev) => Some(*ev), _ => None };
    let a_var = match a_spec { AttrSpec::Var(av) => Some(*av), _ => None };
    let v_var = match v_term { Term::Var(vv) => Some(*vv), _ => None };
    if let Some(ev) = e_var { cand_vars.push(ev); }
    if let Some(av) = a_var { if !cand_vars.contains(&av) { cand_vars.push(av); } }
    if let Some(vv) = v_var { if !cand_vars.contains(&vv) { cand_vars.push(vv); } }

    let mut cand_rows: Vec<Vec<u64>> = Vec::new();
    let e_const_id: Option<u64> = match e_term {
        Term::Const(QueryVal::UInt(u)) => Some(*u),
        Term::Const(QueryVal::Int(i)) if *i >= 0 => Some(*i as u64),
        Term::Const(QueryVal::Raw(w)) => view.decode_eid_raw(*w),
        Term::Const(_) => return Ok(Relation::empty(rel.vars)),
        _ => None,
    };

    let v_pre = match v_term {
        Term::Const(qv) => Some(PreEncodedConst::new(view, qv)?),
        _ => None,
    };

    let push_match = |e: u64, a: u32, v: u64, rows: &mut Vec<Vec<u64>>| -> Result<(), SlateError> {
        if let Some(ec) = e_const_id {
            if e != ec { return Ok(()); }
        }
        if let Some(aid) = fixed_aid {
            if a != aid { return Ok(()); }
        }
        if let Some(ref pre) = v_pre {
            if !pre.matches_db(&view.store.arena, v) {
                return Ok(());
            }
        }
        let eraw = view.encode_eid_raw(e).unwrap_or(0);
        let araw = encode_i48(a as i64).raw;
        // Enforce self-join equality within pattern (e.g. (?x, a, ?x))
        if let (Some(ev), Some(vv)) = (e_var, v_var) {
            if ev == vv && eraw != v {
                return Ok(());
            }
        }
        let mut row = Vec::with_capacity(cand_vars.len());
        for &cv in &cand_vars {
            if Some(cv) == e_var { row.push(eraw); }
            else if Some(cv) == a_var { row.push(araw); }
            else { row.push(v); }
        }
        rows.push(row);
        Ok(())
    };

    match choice {
        IndexChoice::EavPoint | IndexChoice::EavEntity => {
            if let Some(eid) = e_const_id {
                for ent in view.scan_eav(eid, fixed_aid)? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            }
        }
        IndexChoice::AveExact => {
            if let (Some(aid), Term::Const(qv)) = (fixed_aid, v_term) {
                if let Some(k) = query_val_to_key16(qv) {
                    for ent in view.scan_ave_range(aid, &k, &k)? {
                        push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                    }
                } else {
                    for ent in view.scan_ave_attr(aid)? {
                        push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                    }
                }
            } else if let Some(aid) = fixed_aid {
                for ent in view.scan_ave_attr(aid)? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            }
        }
        IndexChoice::AveRange => {
            if let (Some(aid), Some(rh)) = (fixed_aid, ave_range) {
                for ent in view.scan_ave_range(aid, &rh.lo_k, &rh.hi_k)? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            } else if let Some(aid) = fixed_aid {
                for ent in view.scan_ave_attr(aid)? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            }
        }
        IndexChoice::AveAttr => {
            if let Some(aid) = fixed_aid {
                for ent in view.scan_ave_attr(aid)? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            }
        }
        IndexChoice::VaeRef => {
            let v_const_ref = match v_term {
                Term::Const(QueryVal::UInt(u)) => Some(*u),
                Term::Const(QueryVal::Int(i)) if *i >= 0 => Some(*i as u64),
                Term::Const(QueryVal::Raw(w)) => view.decode_eid_raw(*w),
                _ => None,
            };
            if let Some(vr) = v_const_ref {
                for vent in view.scan_vae(vr, fixed_aid)? {
                    let vraw = view.encode_eid_raw(vent.v_ref).unwrap_or(0);
                    push_match(vent.e, vent.a, vraw, &mut cand_rows)?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
                }
            }
        }
        IndexChoice::FullScan => {
            for ent in view.scan_all_eav()? {
                push_match(ent.e, ent.a, ent.v, &mut cand_rows)?;
            }
        }
    }

    let _ = a_col;
    let cand = Relation { vars: cand_vars, rows: cand_rows };
    if rel.vars.is_empty() && rel.rows.len() == 1 {
        return Ok(cand);
    }
    Ok(hash_join(view, rel, cand, buckets))
}

fn index_nested_loop_e<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    e_col: usize,
    _e_term: &Term,
    a_spec: &AttrSpec,
    fixed_aid: Option<u32>,
    a_col: Option<usize>,
    v_term: &Term,
    v_col: Option<usize>,
) -> Result<Relation, SlateError> {
    let mut out_vars = rel.vars.clone();
    let a_new = match a_spec {
        AttrSpec::Var(av) if a_col.is_none() => {
            out_vars.push(*av);
            Some(out_vars.len() - 1)
        }
        _ => None,
    };
    let v_new = match v_term {
        Term::Var(vv) if v_col.is_none() && a_spec_var(a_spec) != Some(*vv) => {
            out_vars.push(*vv);
            Some(out_vars.len() - 1)
        }
        _ => None,
    };

    let mut out_rows = Vec::with_capacity(rel.rows.len());
    let v_pre = match v_term {
        Term::Const(qv) => Some(PreEncodedConst::new(view, qv)?),
        _ => None,
    };
    // Cache EAV lookups per distinct entity in `rel`
    let mut e_cache: HashMap<u64, Vec<EavEntry>> = HashMap::new();

    for row in &rel.rows {
        let eraw = row[e_col];
        let eid = match view.decode_eid_raw(eraw) {
            Some(id) => id,
            None => continue,
        };
        if !e_cache.contains_key(&eid) {
            let ents = view.scan_eav(eid, fixed_aid)?;
            e_cache.insert(eid, ents);
        }
        let ents = &e_cache[&eid];
        for ent in ents {
            if let Some(ac) = a_col {
                let expected_a = encode_i48(ent.a as i64).raw;
                if row[ac] != expected_a { continue; }
            }
            if let Some(vc) = v_col {
                if !raw_vals_equal(view, row[vc], ent.v) { continue; }
            }
            if let Some(ref pre) = v_pre {
                if !pre.matches_db(&view.store.arena, ent.v) { continue; }
            }
            let mut nr = row.clone();
            if a_new.is_some() {
                nr.push(encode_i48(ent.a as i64).raw);
            }
            if v_new.is_some() {
                nr.push(ent.v);
            }
            // If `a` and `v` are the same newly bound variable
            if let (AttrSpec::Var(av), Term::Var(vv)) = (a_spec, v_term) {
                if av == vv && a_new.is_some() && !raw_vals_equal(view, encode_i48(ent.a as i64).raw, ent.v) {
                    continue;
                }
            }
            out_rows.push(nr);
        }
    }
    Ok(Relation { vars: out_vars, rows: out_rows })
}

fn index_nested_loop_v<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    v_col: usize,
    e_term: &Term,
    aid: u32,
    is_ref: bool,
    has_ave: bool,
) -> Result<Relation, SlateError> {
    let mut out_vars = rel.vars.clone();
    let e_var = match e_term { Term::Var(ev) => Some(*ev), _ => None };
    let e_col = e_var.and_then(|ev| rel.var_index(ev));
    let e_new = match e_var {
        Some(ev) if e_col.is_none() => {
            out_vars.push(ev);
            Some(out_vars.len() - 1)
        }
        _ => None,
    };
    let e_const_id = match e_term {
        Term::Const(QueryVal::UInt(u)) => Some(*u),
        Term::Const(QueryVal::Int(i)) if *i >= 0 => Some(*i as u64),
        Term::Const(QueryVal::Raw(w)) => view.decode_eid_raw(*w),
        Term::Const(_) => return Ok(Relation::empty(out_vars)),
        _ => None,
    };

    let mut out_rows = Vec::with_capacity(rel.rows.len());
    let mut lookup_cache: HashMap<u64, Vec<u64>> = HashMap::new();

    for row in &rel.rows {
        let vraw = row[v_col];
        if !lookup_cache.contains_key(&vraw) {
            let mut eids = Vec::new();
            if is_ref {
                if let Some(vr) = view.decode_eid_raw(vraw) {
                    for vent in view.scan_vae(vr, Some(aid))? {
                        eids.push(vent.e);
                    }
                }
            } else if has_ave {
                let k = val64_to_key16(&view.store.arena, 0, Val64 { raw: vraw });
                for aent in view.scan_ave_range(aid, &k, &k)? {
                    if raw_vals_equal(view, aent.v, vraw) {
                        eids.push(aent.e);
                    }
                }
            }
            lookup_cache.insert(vraw, eids);
        }
        for &eid in &lookup_cache[&vraw] {
            if let Some(ec) = e_const_id {
                if eid != ec { continue; }
            }
            let eraw = view.encode_eid_raw(eid).unwrap_or(0);
            if let Some(ec) = e_col {
                if row[ec] != eraw { continue; }
            }
            let mut nr = row.clone();
            if e_new.is_some() {
                nr.push(eraw);
            }
            out_rows.push(nr);
        }
    }
    Ok(Relation { vars: out_vars, rows: out_rows })
}

fn a_spec_var(a: &AttrSpec) -> Option<Var> {
    if let AttrSpec::Var(v) = a { Some(*v) } else { None }
}

fn raw_vals_equal<S: Storage>(view: &DbView<'_, S>, a: u64, b: u64) -> bool {
    if a == b {
        return true;
    }
    let va = Val64 { raw: a };
    let vb = Val64 { raw: b };
    let ka = val64_to_key16(&view.store.arena, 0, va);
    let kb = val64_to_key16(&view.store.arena, 0, vb);
    cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb) == 0
}

fn hash_join<S: Storage>(
    view: &DbView<'_, S>,
    left: Relation,
    right: Relation,
    buckets: &mut HashMap<u64, Vec<usize>>,
) -> Relation {
    let mut shared: Vec<(usize, usize)> = Vec::new();
    let mut right_only: Vec<usize> = Vec::new();
    let mut out_vars = left.vars.clone();

    for (ri, &rv) in right.vars.iter().enumerate() {
        if let Some(li) = left.var_index(rv) {
            shared.push((li, ri));
        } else {
            out_vars.push(rv);
            right_only.push(ri);
        }
    }

    if left.rows.is_empty() || right.rows.is_empty() {
        return Relation::empty(out_vars);
    }

    if shared.is_empty() {
        let mut out_rows = Vec::with_capacity(left.rows.len() * right.rows.len());
        for lr in &left.rows {
            for rr in &right.rows {
                let mut nr = Vec::with_capacity(out_vars.len());
                nr.extend_from_slice(lr);
                for &ri in &right_only {
                    nr.push(rr[ri]);
                }
                out_rows.push(nr);
            }
        }
        return Relation { vars: out_vars, rows: out_rows };
    }

    // Build hash table on the smaller side (`right` vs `left` key0; hash key16 u64 summary for canonical equality)
    let (li0, ri0) = shared[0];
    buckets.clear();
    for (r_idx, rr) in right.rows.iter().enumerate() {
        let key = hash_key_for_raw(view, rr[ri0]);
        buckets.entry(key).or_default().push(r_idx);
    }

    let mut out_rows = Vec::new();
    for lr in &left.rows {
        let key = hash_key_for_raw(view, lr[li0]);
        if let Some(cands) = buckets.get(&key) {
            for &r_idx in cands {
                let rr = &right.rows[r_idx];
                if shared.iter().all(|&(li, ri)| raw_vals_equal(view, lr[li], rr[ri])) {
                    let mut nr = Vec::with_capacity(out_vars.len());
                    nr.extend_from_slice(lr);
                    for &ri in &right_only {
                        nr.push(rr[ri]);
                    }
                    out_rows.push(nr);
                }
            }
        }
    }
    Relation { vars: out_vars, rows: out_rows }
}

fn hash_key_for_raw<S: Storage>(view: &DbView<'_, S>, raw: u64) -> u64 {
    let v = Val64 { raw };
    if val_tag(v) != ValTag::Ref44 {
        return raw.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    let k = val64_to_key16(&view.store.arena, 0, v);
    let mut lo = [0u8; 8];
    lo.copy_from_slice(&k.bytes[0..8]);
    let mut hi = [0u8; 8];
    hi.copy_from_slice(&k.bytes[8..16]);
    u64::from_le_bytes(lo) ^ u64::from_le_bytes(hi).rotate_left(17)
}

fn eval_pred_filter<S: Storage>(
    view: &DbView<'_, S>,
    mut rel: Relation,
    op: PredOp,
    lhs: &Term,
    rhs: &Term,
) -> Result<Relation, SlateError> {
    let l_pre = match lhs {
        Term::Const(qv) => Some(PreEncodedConst::new(view, qv)?),
        _ => None,
    };
    let r_pre = match rhs {
        Term::Const(qv) => Some(PreEncodedConst::new(view, qv)?),
        _ => None,
    };
    let mut err: Option<SlateError> = None;
    rel.rows.retain(|row| {
        if err.is_some() {
            return false;
        }
        match eval_pred_row(view, &rel.vars, row, op, lhs, rhs, l_pre.as_ref(), r_pre.as_ref()) {
            Ok(b) => b,
            Err(e) => {
                err = Some(e);
                false
            }
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(rel)
}

fn eval_pred_row<S: Storage>(
    view: &DbView<'_, S>,
    vars: &[Var],
    row: &[u64],
    op: PredOp,
    lhs: &Term,
    rhs: &Term,
    l_pre: Option<&PreEncodedConst>,
    r_pre: Option<&PreEncodedConst>,
) -> Result<bool, SlateError> {
    let l_raw = match lhs {
        Term::Var(v) => Some(row[vars.iter().position(|x| x == v).ok_or_else(|| {
            SlateError::InvalidQuery(format!("unbound variable {:?} in predicate", v))
        })?]),
        _ => None,
    };
    let r_raw = match rhs {
        Term::Var(v) => Some(row[vars.iter().position(|x| x == v).ok_or_else(|| {
            SlateError::InvalidQuery(format!("unbound variable {:?} in predicate", v))
        })?]),
        _ => None,
    };

    match (l_raw, lhs, r_raw, rhs) {
        (Some(a), _, Some(b), _) => match op {
            PredOp::StrStartsWith => {
                let sa = read_db_str(view.store, a);
                let sb = read_db_str(view.store, b);
                Ok(matches!((sa, sb), (Some(x), Some(y)) if x.starts_with(y.as_str())))
            }
            PredOp::StrContains => {
                let sa = read_db_str(view.store, a);
                let sb = read_db_str(view.store, b);
                Ok(matches!((sa, sb), (Some(x), Some(y)) if x.contains(y.as_str())))
            }
            _ => {
                let va = Val64 { raw: a };
                let vb = Val64 { raw: b };
                let ka = val64_to_key16(&view.store.arena, 0, va);
                let kb = val64_to_key16(&view.store.arena, 0, vb);
                let c = cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb);
                Ok(match op {
                    PredOp::Eq => c == 0,
                    PredOp::Ne => c != 0,
                    PredOp::Lt => c < 0,
                    PredOp::Le => c <= 0,
                    PredOp::Gt => c > 0,
                    PredOp::Ge => c >= 0,
                    _ => false,
                })
            }
        },
        (Some(a), _, None, Term::Const(qv)) => match op {
            PredOp::StrStartsWith => {
                if let QueryVal::Str(pat) = qv {
                    Ok(read_db_str(view.store, a).map(|s| s.starts_with(pat.as_str())).unwrap_or(false))
                } else {
                    Ok(false)
                }
            }
            PredOp::StrContains => {
                if let QueryVal::Str(pat) = qv {
                    Ok(read_db_str(view.store, a).map(|s| s.contains(pat.as_str())).unwrap_or(false))
                } else {
                    Ok(false)
                }
            }
            _ => {
                let c = match r_pre {
                    Some(pre) => pre.cmp_db(&view.store.arena, a),
                    None => cmp_db_vs_qv(view, a, qv)?,
                };
                Ok(match op {
                    PredOp::Eq => c == 0,
                    PredOp::Ne => c != 0,
                    PredOp::Lt => c < 0,
                    PredOp::Le => c <= 0,
                    PredOp::Gt => c > 0,
                    PredOp::Ge => c >= 0,
                    _ => false,
                })
            }
        },
        (None, Term::Const(qv), Some(b), _) => {
            let c = -match l_pre {
                Some(pre) => pre.cmp_db(&view.store.arena, b),
                None => cmp_db_vs_qv(view, b, qv)?,
            };
            Ok(match op {
                PredOp::Eq => c == 0,
                PredOp::Ne => c != 0,
                PredOp::Lt => c < 0,
                PredOp::Le => c <= 0,
                PredOp::Gt => c > 0,
                PredOp::Ge => c >= 0,
                _ => false,
            })
        }
        _ => Ok(true),
    }
}

fn eval_or<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    branches: &[Vec<WhereClause>],
    join_vars: Option<&[Var]>,
    derived: &DerivedRelMap,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    if branches.is_empty() {
        return Ok(Relation::empty(rel.vars));
    }
    let out_vars: Vec<Var> = match join_vars {
        Some(jv) => jv.to_vec(),
        None => {
            let mut vs = Vec::new();
            for c in &branches[0] {
                collect_clause_vars(c, &mut vs);
            }
            vs
        }
    };

    let mut union_rows = Vec::new();
    for br in branches {
        let br_rel = eval_clauses_with_rules(view, br, Some(rel.clone()), derived, None, scratch)?;
        // Project br_rel to union of `rel.vars` and `out_vars`
        let mut target_vars = rel.vars.clone();
        for &ov in &out_vars {
            if !target_vars.contains(&ov) {
                target_vars.push(ov);
            }
        }
        let mut col_map = Vec::with_capacity(target_vars.len());
        let mut ok = true;
        for tv in &target_vars {
            if let Some(i) = br_rel.var_index(*tv) {
                col_map.push(i);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for r in &br_rel.rows {
            let mut nr = Vec::with_capacity(col_map.len());
            for &ci in &col_map {
                nr.push(r[ci]);
            }
            union_rows.push(nr);
        }
        if union_rows.len() > 0 && target_vars != rel.vars {
            // keep consistent target_vars across branches
        }
    }

    let mut final_vars = rel.vars.clone();
    for &ov in &out_vars {
        if !final_vars.contains(&ov) {
            final_vars.push(ov);
        }
    }
    Ok(Relation { vars: final_vars, rows: union_rows })
}

fn eval_not<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    inner: &[WhereClause],
    join_vars: Option<&[Var]>,
    derived: &DerivedRelMap,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    if rel.rows.is_empty() {
        return Ok(rel);
    }
    let jvars: Vec<Var> = match join_vars {
        Some(jv) => jv.to_vec(),
        None => {
            let mut inner_vs = Vec::new();
            for ic in inner {
                collect_clause_vars(ic, &mut inner_vs);
            }
            rel.vars.iter().copied().filter(|v| inner_vs.contains(v)).collect()
        }
    };

    let j_cols: Vec<usize> = jvars.iter().filter_map(|v| rel.var_index(*v)).collect();
    let j_rel_vars: Vec<Var> = j_cols.iter().map(|&c| rel.vars[c]).collect();

    // Evaluate inner clauses with projected `j_rel_vars`
    let mut sub_init = Relation::empty(j_rel_vars.clone());
    for row in &rel.rows {
        let proj: Vec<u64> = j_cols.iter().map(|&c| row[c]).collect();
        if !sub_init.rows.contains(&proj) {
            sub_init.rows.push(proj);
        }
    }

    let matched = eval_clauses_with_rules(view, inner, Some(sub_init), derived, None, scratch)?;
    let match_cols: Vec<usize> = j_rel_vars
        .iter()
        .filter_map(|v| matched.var_index(*v))
        .collect();
    if match_cols.len() != j_rel_vars.len() {
        return Ok(rel);
    }

    let mut out_rows = Vec::with_capacity(rel.rows.len());
    for row in rel.rows {
        let is_matched = matched.rows.iter().any(|mr| {
            j_cols
                .iter()
                .zip(match_cols.iter())
                .all(|(&lc, &mc)| raw_vals_equal(view, row[lc], mr[mc]))
        });
        if !is_matched {
            out_rows.push(row);
        }
    }
    Ok(Relation { vars: rel.vars, rows: out_rows })
}

fn eval_rule_call<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    args: &[Term],
    tuples: &[Vec<u64>],
    buckets: &mut HashMap<u64, Vec<usize>>,
) -> Result<Relation, SlateError> {
    let mut cand_vars: Vec<Var> = Vec::new();
    let mut arg_var_pos: Vec<(usize, usize)> = Vec::new();
    for (ai, t) in args.iter().enumerate() {
        if let Term::Var(v) = t {
            if let Some(pos) = cand_vars.iter().position(|x| x == v) {
                arg_var_pos.push((ai, pos));
            } else {
                let pos = cand_vars.len();
                cand_vars.push(*v);
                arg_var_pos.push((ai, pos));
            }
        }
    }

    let mut cand_rows = Vec::new();
    for tup in tuples {
        if tup.len() != args.len() {
            continue;
        }
        let mut ok = true;
        for (ai, t) in args.iter().enumerate() {
            if let Term::Const(qv) = t {
                if !vals_equal_with_const(view, tup[ai], qv)? {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let mut row = vec![0u64; cand_vars.len()];
        let mut seen = vec![false; cand_vars.len()];
        for &(ai, pos) in &arg_var_pos {
            if seen[pos] && !raw_vals_equal(view, row[pos], tup[ai]) {
                ok = false;
                break;
            }
            row[pos] = tup[ai];
            seen[pos] = true;
        }
        if ok {
            cand_rows.push(row);
        }
    }

    let cand = Relation { vars: cand_vars, rows: cand_rows };
    Ok(hash_join(view, rel, cand, buckets))
}

fn extract_numeric_f64<S: Storage>(view: &DbView<'_, S>, raw: u64) -> Option<f64> {
    let v = Val64 { raw };
    match val_tag(v) {
        ValTag::I48 => Some(decode_i48(v) as f64),
        ValTag::F64 => Some(f64::from_bits(raw << 3)),
        ValTag::Ref44 => view.store.read_i64(StrataRef { slot_base: 0, val: v }).map(|x| x as f64),
        _ => None,
    }
}

fn extract_numeric_i64<S: Storage>(view: &DbView<'_, S>, raw: u64) -> Option<i64> {
    let v = Val64 { raw };
    match val_tag(v) {
        ValTag::I48 => Some(decode_i48(v)),
        ValTag::Ref44 => view.store.read_i64(StrataRef { slot_base: 0, val: v }),
        _ => None,
    }
}

fn eval_find_exprs<S: Storage>(
    view: &DbView<'_, S>,
    exprs: &[FindExpr],
    rel: &Relation,
    out_store: &mut StrataStore,
) -> Result<Vec<Vec<StrataRef>>, SlateError> {
    let has_agg = exprs.iter().any(|e| !matches!(e, FindExpr::Var(_)));
    if !has_agg {
        if rel.rows.is_empty() {
            return Ok(Vec::new());
        }
        let cols: Vec<usize> = exprs
            .iter()
            .map(|e| match e {
                FindExpr::Var(v) => rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery(format!("unbound var {:?}", v))),
                _ => unreachable!(),
            })
            .collect::<Result<Vec<_>, _>>()?;

        // Deduplicate relation rows cleanly (set semantics) without per-row Vec allocations
        let mut seen_keys: HashMap<u64, Vec<usize>> = HashMap::with_capacity(rel.rows.len());
        let mut out_rows = Vec::with_capacity(rel.rows.len());
        for (r_idx, row) in rel.rows.iter().enumerate() {
            let mut hk = 0u64;
            for &c in &cols {
                hk = hk.rotate_left(13) ^ hash_key_for_raw(view, row[c]);
            }
            let bucket = seen_keys.entry(hk).or_default();
            let dup = bucket.iter().any(|&prev_idx| {
                let prev = &rel.rows[prev_idx];
                cols.iter().all(|&c| raw_vals_equal(view, prev[c], row[c]))
            });
            if !dup {
                bucket.push(r_idx);
                let mut refs = Vec::with_capacity(cols.len());
                for &c in &cols {
                    let r = export_val_from_db(view.store, Val64 { raw: row[c] }, out_store)
                        .ok_or(SlateError::ArenaFull)?;
                    refs.push(r);
                }
                out_rows.push(refs);
            }
        }
        return Ok(out_rows);
    }

    // Grouped aggregation by all `FindExpr::Var` positions
    let group_cols: Vec<usize> = exprs
        .iter()
        .filter_map(|e| if let FindExpr::Var(v) = e { rel.var_index(*v) } else { None })
        .collect();

    let mut groups: Vec<(Vec<u64>, Vec<usize>)> = Vec::new();
    for (r_idx, row) in rel.rows.iter().enumerate() {
        let gkey: Vec<u64> = group_cols.iter().map(|&c| row[c]).collect();
        if let Some((_, idxs)) = groups.iter_mut().find(|(k, _)| {
            k.iter().zip(gkey.iter()).all(|(&a, &b)| raw_vals_equal(view, a, b))
        }) {
            idxs.push(r_idx);
        } else {
            groups.push((gkey, vec![r_idx]));
        }
    }
    // Empty relation with no group keys still returns 1 aggregate row (count=0)
    if groups.is_empty() && group_cols.is_empty() {
        groups.push((Vec::new(), Vec::new()));
    }

    let mut out_rows = Vec::with_capacity(groups.len());
    for (gkey, r_idxs) in groups {
        let mut refs = Vec::with_capacity(exprs.len());
        let mut g_pos = 0usize;
        for expr in exprs {
            let sref = match expr {
                FindExpr::Var(_) => {
                    let raw = gkey[g_pos];
                    g_pos += 1;
                    export_val_from_db(view.store, Val64 { raw }, out_store)
                        .ok_or(SlateError::ArenaFull)?
                }
                FindExpr::Count(_) => {
                    out_store.int(r_idxs.len() as i64).ok_or(SlateError::ArenaFull)?
                }
                FindExpr::CountDistinct(v) => {
                    let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                    let mut uniq: Vec<u64> = Vec::new();
                    for &ri in &r_idxs {
                        let rv = rel.rows[ri][c];
                        if !uniq.iter().any(|&u| raw_vals_equal(view, u, rv)) {
                            uniq.push(rv);
                        }
                    }
                    out_store.int(uniq.len() as i64).ok_or(SlateError::ArenaFull)?
                }
                FindExpr::Sum(v) => {
                    let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                    let mut is_float = false;
                    let mut isum: i128 = 0;
                    let mut fsum: f64 = 0.0;
                    for &ri in &r_idxs {
                        let raw = rel.rows[ri][c];
                        if val_tag(Val64 { raw }) == ValTag::F64 {
                            if !is_float {
                                fsum = isum as f64;
                                is_float = true;
                            }
                            fsum += extract_numeric_f64(view, raw).unwrap_or(0.0);
                        } else if is_float {
                            fsum += extract_numeric_f64(view, raw).unwrap_or(0.0);
                        } else {
                            isum += extract_numeric_i64(view, raw).unwrap_or(0) as i128;
                        }
                    }
                    if is_float {
                        StrataStore::f64(fsum)
                    } else {
                        out_store.int(isum as i64).ok_or(SlateError::ArenaFull)?
                    }
                }
                FindExpr::Avg(v) => {
                    let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                    if r_idxs.is_empty() {
                        StrataStore::nil()
                    } else {
                        let sum: f64 = r_idxs
                            .iter()
                            .filter_map(|&ri| extract_numeric_f64(view, rel.rows[ri][c]))
                            .sum();
                        StrataStore::f64(sum / (r_idxs.len() as f64))
                    }
                }
                FindExpr::Min(v) => {
                    let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                    let mut best: Option<u64> = None;
                    for &ri in &r_idxs {
                        let cand = rel.rows[ri][c];
                        best = match best {
                            None => Some(cand),
                            Some(b) => {
                                let vc = Val64 { raw: cand };
                                let vb = Val64 { raw: b };
                                let kc = val64_to_key16(&view.store.arena, 0, vc);
                                let kb = val64_to_key16(&view.store.arena, 0, vb);
                                if cmp_val64_exact(&view.store.arena, 0, vc, &kc, 0, vb, &kb) < 0 {
                                    Some(cand)
                                } else {
                                    Some(b)
                                }
                            }
                        };
                    }
                    match best {
                        Some(raw) => export_val_from_db(view.store, Val64 { raw }, out_store)
                            .ok_or(SlateError::ArenaFull)?,
                        None => StrataStore::nil(),
                    }
                }
                FindExpr::Max(v) => {
                    let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                    let mut best: Option<u64> = None;
                    for &ri in &r_idxs {
                        let cand = rel.rows[ri][c];
                        best = match best {
                            None => Some(cand),
                            Some(b) => {
                                let vc = Val64 { raw: cand };
                                let vb = Val64 { raw: b };
                                let kc = val64_to_key16(&view.store.arena, 0, vc);
                                let kb = val64_to_key16(&view.store.arena, 0, vb);
                                if cmp_val64_exact(&view.store.arena, 0, vc, &kc, 0, vb, &kb) > 0 {
                                    Some(cand)
                                } else {
                                    Some(b)
                                }
                            }
                        };
                    }
                    match best {
                        Some(raw) => export_val_from_db(view.store, Val64 { raw }, out_store)
                            .ok_or(SlateError::ArenaFull)?,
                        None => StrataStore::nil(),
                    }
                }
            };
            refs.push(sref);
        }
        out_rows.push(refs);
    }
    Ok(out_rows)
}

fn project_and_export<S: Storage>(
    view: &DbView<'_, S>,
    query: &Query,
    rel: &Relation,
) -> Result<(StrataStore, StrataRef), SlateError> {
    let mut sorted_opt: Option<Relation> = None;
    if !query.order_by.is_empty() && !rel.rows.is_empty() {
        let mut srel = rel.clone();
        let ord_cols: Vec<(usize, OrderDir)> = query
            .order_by
            .iter()
            .filter_map(|o| srel.var_index(o.var).map(|c| (c, o.dir)))
            .collect();
        srel.rows.sort_by(|ra, rb| {
            for &(c, dir) in &ord_cols {
                let va = Val64 { raw: ra[c] };
                let vb = Val64 { raw: rb[c] };
                let ka = val64_to_key16(&view.store.arena, 0, va);
                let kb = val64_to_key16(&view.store.arena, 0, vb);
                let cmp = cmp_val64_exact(&view.store.arena, 0, va, &ka, 0, vb, &kb);
                if cmp != 0 {
                    let ord = if cmp < 0 { std::cmp::Ordering::Less } else { std::cmp::Ordering::Greater };
                    return if dir == OrderDir::Asc { ord } else { ord.reverse() };
                }
            }
            std::cmp::Ordering::Equal
        });
        sorted_opt = Some(srel);
    }
    let rel_ref = sorted_opt.as_ref().unwrap_or(rel);

    let mut out_store = StrataStore::new();
    match &query.find {
        FindSpec::Rel(exprs) => {
            let mut rows = eval_find_exprs(view, exprs, rel_ref, &mut out_store)?;
            if query.offset > 0 {
                if query.offset >= rows.len() {
                    rows.clear();
                } else {
                    rows.drain(0..query.offset);
                }
            }
            if let Some(lim) = query.limit {
                rows.truncate(lim);
            }
            let mut vec_elems = Vec::with_capacity(rows.len());
            for row in rows {
                let tup = out_store.vec_from_slice(&row).ok_or(SlateError::ArenaFull)?;
                vec_elems.push(tup);
            }
            let root = out_store.vec_from_slice(&vec_elems).ok_or(SlateError::ArenaFull)?;
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Coll(expr) => {
            let mut rows = eval_find_exprs(view, std::slice::from_ref(expr), rel_ref, &mut out_store)?;
            if query.offset > 0 {
                if query.offset >= rows.len() {
                    rows.clear();
                } else {
                    rows.drain(0..query.offset);
                }
            }
            if let Some(lim) = query.limit {
                rows.truncate(lim);
            }
            let elems: Vec<StrataRef> = rows.into_iter().map(|r| r[0]).collect();
            let root = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Tuple(exprs) => {
            let rows = eval_find_exprs(view, exprs, rel_ref, &mut out_store)?;
            let root = if let Some(first) = rows.first() {
                out_store.vec_from_slice(first).ok_or(SlateError::ArenaFull)?
            } else {
                StrataStore::nil()
            };
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Scalar(expr) => {
            let rows = eval_find_exprs(view, std::slice::from_ref(expr), rel_ref, &mut out_store)?;
            let root = if let Some(first) = rows.first() {
                first[0]
            } else {
                StrataStore::nil()
            };
            out_store.freeze();
            Ok((out_store, root))
        }
    }
}

#[allow(dead_code)]
fn _unused_helpers() {
    let _ = (KIND_RECORD, KIND_SLICE_VIEW, KIND_VEC, zero_key16(0), max_key16(0));
    let _ = (import_val_to_db, resolve_query_val::<crate::storage::MemStorage>);
    let _ = (OrderBy { var: Var(0), dir: OrderDir::Asc }, header_kind(0));
}
