use std::collections::{HashMap, HashSet};
use strata::node::{header_kind, header_len, read_bytes_from_arena, resolve_rel_addr};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    I48_MAX, I48_MIN, KIND_RECORD, KIND_SLICE_VIEW, KIND_STR, KIND_VEC, Val64, ValTag,
    decode_i48, decode_inline_bytes, decode_ref44, encode_i48, val_tag,
};
use crate::arena_log::{export_val_from_db, import_val_to_db};
use crate::blob::read_blob_ref_from_arena;
use crate::block::{AveEntry, EavEntry, VaeEntry};
use crate::collation::{
    CollationKey16, RANK_STR, cmp_key16, cmp_val64_exact, max_key16, val64_to_key16, zero_key16,
};
use crate::long_key::LONG_KEY_MIN_LEN;
use crate::db::{SlateDb, SlateError, SlateSnapshot, TxPrimitive, encode_tx_primitive};
use crate::lsm::{
    BlockCache, Manifest, RoaringAttrIndex, decode_columnar_segment, decode_wide_chunk,
};
use crate::planner::{
    AveRangeHint, IndexChoice, QueryPlan, collect_clause_vars, plan_clauses, query_val_to_key16,
};
use crate::query_ast::{
    AttrSpec, Bind, FindExpr, FindSpec, OrderBy, OrderDir, PredOp, Query, QueryVal, Term, Var,
    WhereClause,
};
use crate::rules::{DerivedRelMap, evaluate_rules};
use crate::schema::{AttrTelemetryTable, Cardinality, SchemaRegistry};
use crate::storage::Storage;

pub struct DbView<'a, S: Storage> {
    pub manifest: &'a Manifest,
    pub store: &'a StrataStore,
    pub schema: &'a SchemaRegistry,
    pub storage: &'a S,
    pub cache: &'a BlockCache,
    pub telemetry: Option<&'a AttrTelemetryTable>,
    pub roaring: Option<&'a RoaringAttrIndex>,
    pub columnar_fresh: bool,
}

impl<'a, S: Storage> DbView<'a, S> {
    pub fn from_db(db: &'a SlateDb<S>) -> Self {
        Self {
            manifest: &db.manifest,
            store: &db.store,
            schema: &db.schema,
            storage: &db.storage,
            cache: &db.cache,
            telemetry: Some(&db.telemetry),
            roaring: Some(&db.roaring),
            columnar_fresh: db.is_columnar_fresh(),
        }
    }

    pub fn scan_eav(&self, e: u64, a_opt: Option<u32>) -> Result<Vec<EavEntry>, SlateError> {
        Ok(self.manifest.eav.scan_entity(e, a_opt, self.storage, self.cache)?)
    }

    pub fn scan_all_eav(&self) -> Result<Vec<EavEntry>, SlateError> {
        Ok(self.manifest.eav.scan_all_live(self.storage, self.cache)?)
    }

    pub fn scan_ave_range(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        hi_k: &CollationKey16,
    ) -> Result<Vec<AveEntry>, SlateError> {
        Ok(self.manifest.ave.scan_range(a, lo_k, 0, hi_k, u64::MAX, self.storage, self.cache)?)
    }

    pub fn scan_ave_attr(&self, a: u32) -> Result<Vec<AveEntry>, SlateError> {
        Ok(self.manifest.ave.scan_attr(a, self.storage, self.cache)?)
    }

    pub fn scan_vae(&self, v_ref: u64, a_opt: Option<u32>) -> Result<Vec<VaeEntry>, SlateError> {
        Ok(self.manifest.vae.scan_ref(v_ref, a_opt, self.storage, self.cache)?)
    }

    pub fn visit_eav<F>(&self, e: u64, a_opt: Option<u32>, f: F) -> Result<(), SlateError>
    where
        F: FnMut(u64, u32, u64) -> bool,
    {
        if let (Some(a), Some(t)) = (a_opt, self.telemetry) {
            t.record_eav_read(a);
        }
        Ok(self.manifest.eav.visit_entity_live(e, a_opt, self.storage, self.cache, f)?)
    }

    pub fn visit_ave_range<F>(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        hi_k: &CollationKey16,
        f: F,
    ) -> Result<(), SlateError>
    where
        F: FnMut(u32, CollationKey16, u64, u64) -> bool,
    {
        if let Some(t) = self.telemetry {
            t.record_ave_read(a);
            if lo_k.bytes == hi_k.bytes {
                t.record_ave_point_read(a);
            }
        }
        Ok(self.manifest.ave.visit_range_live(a, lo_k, 0, hi_k, u64::MAX, self.storage, self.cache, f)?)
    }

    pub fn visit_ave_attr<F>(&self, a: u32, f: F) -> Result<(), SlateError>
    where
        F: FnMut(u32, CollationKey16, u64, u64) -> bool,
    {
        if let Some(t) = self.telemetry {
            t.record_ave_read(a);
        }
        Ok(self.manifest.ave.visit_attr_live(a, self.storage, self.cache, f)?)
    }

    pub fn visit_vae<F>(&self, v_ref: u64, a_opt: Option<u32>, f: F) -> Result<(), SlateError>
    where
        F: FnMut(u64, u32, u64) -> bool,
    {
        Ok(self.manifest.vae.visit_ref_live(v_ref, a_opt, self.storage, self.cache, f)?)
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

    pub fn read_str_val(&self, raw: u64) -> Option<String> {
        let v = Val64 { raw };
        if let Some(bref) = read_blob_ref_from_arena(&self.store.arena, 0, v) {
            if !bref.is_str {
                return None;
            }
            let bytes = self.manifest.blobs.read_all(self.storage, &bref.root_hash).ok()?;
            return String::from_utf8(bytes).ok();
        }
        let r = StrataRef { slot_base: 0, val: v };
        let bytes = self.store.read_bytes(r)?;
        String::from_utf8(bytes).ok()
    }

    pub fn export_val_full(&self, db_val: Val64, out_store: &mut StrataStore) -> Option<StrataRef> {
        if let Some(bref) = read_blob_ref_from_arena(&self.store.arena, 0, db_val) {
            let bytes = self.manifest.blobs.read_all(self.storage, &bref.root_hash).ok()?;
            if bref.is_str {
                return out_store.str_bytes(&bytes);
            } else {
                return out_store.bin(&bytes);
            }
        }
        export_val_from_db(self.store, db_val, out_store)
    }
}

#[derive(Clone, Debug)]
pub struct Relation {
    pub vars: Vec<Var>,
    pub width: usize,
    pub num_rows: usize,
    pub data: Vec<u64>,
    pub distinct: bool,
}

impl Relation {
    pub fn unit() -> Self {
        Self {
            vars: Vec::new(),
            width: 0,
            num_rows: 1,
            data: Vec::new(),
            distinct: true,
        }
    }

    pub fn empty(vars: Vec<Var>) -> Self {
        let width = vars.len();
        Self {
            vars,
            width,
            num_rows: 0,
            data: Vec::new(),
            distinct: true,
        }
    }

    pub fn from_parts(vars: Vec<Var>, data: Vec<u64>, distinct: bool) -> Self {
        let width = vars.len();
        let num_rows = if width == 0 {
            if data.is_empty() { 0 } else { 1 }
        } else {
            data.len() / width
        };
        Self { vars, width, num_rows, data, distinct }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.num_rows == 0
    }

    #[inline]
    pub fn row(&self, idx: usize) -> &[u64] {
        let start = idx * self.width;
        &self.data[start..start + self.width]
    }

    #[inline]
    pub fn row_mut(&mut self, idx: usize) -> &mut [u64] {
        let start = idx * self.width;
        &mut self.data[start..start + self.width]
    }

    #[inline]
    pub fn push_row(&mut self, slice: &[u64]) {
        debug_assert_eq!(slice.len(), self.width);
        self.data.extend_from_slice(slice);
        self.num_rows += 1;
    }

    pub fn var_index(&self, v: Var) -> Option<usize> {
        self.vars.iter().position(|x| *x == v)
    }

    pub fn retain_rows<F>(&mut self, mut keep: F)
    where
        F: FnMut(&[u64]) -> bool,
    {
        if self.width == 0 {
            if self.num_rows > 0 && !keep(&[]) {
                self.num_rows = 0;
            }
            return;
        }
        let w = self.width;
        let mut write = 0usize;
        for r in 0..self.num_rows {
            let s = r * w;
            if keep(&self.data[s..s + w]) {
                if write != r {
                    self.data.copy_within(s..s + w, write * w);
                }
                write += 1;
            }
        }
        self.data.truncate(write * w);
        self.num_rows = write;
    }
}

#[derive(Default)]
pub struct FlatHashIndex {
    pub heads: Vec<u32>,
    pub next: Vec<u32>,
    pub hashes: Vec<u64>,
    pub mask: usize,
}

impl FlatHashIndex {
    pub fn reset(&mut self, n: usize) {
        let cap = (n.saturating_mul(2)).next_power_of_two().max(16);
        if self.heads.len() < cap {
            self.heads.resize(cap, u32::MAX);
        }
        self.heads[..cap].fill(u32::MAX);
        self.next.clear();
        self.next.reserve(n);
        self.hashes.clear();
        self.hashes.reserve(n);
        self.mask = cap - 1;
    }

    #[inline]
    pub fn insert(&mut self, row_idx: usize, h: u64) {
        let b = (h as usize) & self.mask;
        let prev = self.heads[b];
        self.next.push(prev);
        self.hashes.push(h);
        self.heads[b] = row_idx as u32;
    }

    #[inline]
    pub fn head(&self, h: u64) -> u32 {
        self.heads[(h as usize) & self.mask]
    }
}

#[derive(Default)]
pub struct QueryScratch {
    pub flat_hash: FlatHashIndex,
    pub temp_store: Option<StrataStore>,
}

impl QueryScratch {
    pub fn new() -> Self {
        Self {
            flat_hash: FlatHashIndex::default(),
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
        let cache = BlockCache::new();
        let view = DbView {
            manifest: &self.manifest,
            store: &self.store,
            schema: &self.schema,
            storage,
            cache: &cache,
            telemetry: None,
            roaring: Some(&self.roaring),
            columnar_fresh: false,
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

pub(crate) fn vals_equal_with_const<S: Storage>(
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

fn build_initial_relation<S: Storage>(
    view: &DbView<'_, S>,
    binds: &[Bind],
    bind_store: &mut StrataStore,
    flat_hash: &mut FlatHashIndex,
) -> Result<Relation, SlateError> {
    let mut rel = Relation::unit();
    for b in binds {
        match b {
            Bind::Scalar(var, qv) => {
                let (val, in_tmp) = encode_qv_into_scratch(view, qv, bind_store)?;
                let _ = in_tmp;
                if let Some(col) = rel.var_index(*var) {
                    rel.retain_rows(|r| r[col] == val.raw);
                } else {
                    let old_w = rel.width;
                    let new_w = old_w + 1;
                    let mut next_data = Vec::with_capacity(rel.num_rows * new_w);
                    for r in 0..rel.num_rows {
                        next_data.extend_from_slice(rel.row(r));
                        next_data.push(val.raw);
                    }
                    rel.vars.push(*var);
                    rel.width = new_w;
                    rel.data = next_data;
                }
            }
            Bind::Coll(var, vals) => {
                let mut enc = Vec::with_capacity(vals.len());
                for qv in vals {
                    let (v, _) = encode_qv_into_scratch(view, qv, bind_store)?;
                    enc.push(v.raw);
                }
                if let Some(col) = rel.var_index(*var) {
                    rel.retain_rows(|r| enc.contains(&r[col]));
                } else {
                    let old_w = rel.width;
                    let new_w = old_w + 1;
                    let mut next_data = Vec::with_capacity(rel.num_rows * enc.len().max(1) * new_w);
                    for r in 0..rel.num_rows {
                        let row = rel.row(r);
                        for &val in &enc {
                            next_data.extend_from_slice(row);
                            next_data.push(val);
                        }
                    }
                    rel.vars.push(*var);
                    rel.width = new_w;
                    rel.data = next_data;
                    rel.distinct = false;
                }
            }
            Bind::Rel(vars, tuples) => {
                let mut sub = Relation::empty(vars.clone());
                sub.data.reserve(tuples.len() * vars.len());
                for tup in tuples {
                    if tup.len() != vars.len() {
                        return Err(SlateError::InvalidQuery("Bind::Rel tuple width mismatch".into()));
                    }
                    for qv in tup {
                        let (v, _) = encode_qv_into_scratch(view, qv, bind_store)?;
                        sub.data.push(v.raw);
                    }
                    sub.num_rows += 1;
                }
                sub.distinct = false;
                rel = hash_join(view, rel, sub, flat_hash);
            }
            Bind::Strata(var, _sref) => {
                let _ = var;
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
        Some(build_initial_relation(view, &rel_binds, &mut bind_store, &mut scratch.flat_hash)?)
    };

    let derived = if query.rules.rules.is_empty() {
        HashMap::new()
    } else {
        evaluate_rules(view, &query.rules, scratch)?
    };

    let mut final_live: HashSet<Var> = HashSet::new();
    let has_agg = collect_find_live_vars(&query.find, &mut final_live);
    for ob in &query.order_by {
        final_live.insert(ob.var);
    }
    let live_opt = if !has_agg { Some(&final_live) } else { None };

    let rel = if extra_clauses.is_empty() && scalar_map.is_empty() {
        eval_planned_clauses_inner(
            view,
            &query.where_clauses,
            plan,
            initial,
            &derived,
            None,
            live_opt,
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
        eval_planned_clauses_inner(
            view,
            &combined,
            &combined_plan,
            initial,
            &derived,
            None,
            live_opt,
            scratch,
        )?
    };

    project_and_export(view, query, &rel, &mut scratch.flat_hash)
}

fn collect_find_live_vars(find: &FindSpec, out: &mut HashSet<Var>) -> bool {
    let mut has_agg = false;
    let mut add_expr = |e: &FindExpr| match e {
        FindExpr::Var(v) => {
            out.insert(*v);
        }
        FindExpr::Count(v)
        | FindExpr::CountDistinct(v)
        | FindExpr::Sum(v)
        | FindExpr::Avg(v)
        | FindExpr::Min(v)
        | FindExpr::Max(v) => {
            has_agg = true;
            out.insert(*v);
        }
    };
    match find {
        FindSpec::Rel(es) | FindSpec::Tuple(es) => {
            for e in es {
                add_expr(e);
            }
        }
        FindSpec::Coll(e) | FindSpec::Scalar(e) => add_expr(e),
    }
    has_agg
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
    eval_planned_clauses_inner(view, clauses, &plan, initial, derived, delta_override, None, scratch)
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
    eval_planned_clauses_inner(view, clauses, plan, initial, derived, delta_override, None, scratch)
}

fn eval_planned_clauses_inner<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    plan: &QueryPlan,
    initial: Option<Relation>,
    derived: &DerivedRelMap,
    delta_override: Option<(usize, &[Vec<u64>])>,
    final_live_vars: Option<&HashSet<Var>>,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    if initial.is_none() && delta_override.is_none() {
        if let Some((cycle_clauses, var_order)) = crate::wcoj::detect_wcoj_cycle(view, clauses) {
            let cycle_set: HashSet<usize> = cycle_clauses.iter().copied().collect();
            let rel = crate::wcoj::eval_wcoj_component(view, clauses, &cycle_clauses, &var_order)?;
            let rem_steps: Vec<_> = plan
                .steps
                .iter()
                .filter(|st| !cycle_set.contains(&st.clause_idx))
                .cloned()
                .collect();
            if rem_steps.is_empty() {
                return Ok(rel);
            }
            let rem_plan = QueryPlan { steps: rem_steps };
            return eval_planned_clauses_inner_body(
                view,
                clauses,
                &rem_plan,
                Some(rel),
                derived,
                None,
                final_live_vars,
                scratch,
            );
        }
    }
    eval_planned_clauses_inner_body(
        view,
        clauses,
        plan,
        initial,
        derived,
        delta_override,
        final_live_vars,
        scratch,
    )
}

fn try_wide_chunk_scan<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    plan: &QueryPlan,
) -> Result<Option<(Relation, HashSet<usize>)>, SlateError> {
    if view.manifest.wide_chunks.is_empty() || view.manifest.wide_groups.is_empty() {
        return Ok(None);
    }
    // Group top-level patterns by entity variable `e_var` where `a` is static & Cardinality::One
    let mut by_evar: HashMap<Var, Vec<(usize, u32, Term)>> = HashMap::new();
    for (c_idx, cl) in clauses.iter().enumerate() {
        if let WhereClause::Pattern { e: Term::Var(ev), a, v } = cl {
            let aid = match a {
                AttrSpec::Id(id) => *id,
                AttrSpec::Name(nm) => match view.store.syms.lookup(nm.as_bytes()) {
                    Some(id) => id,
                    None => return Ok(None),
                },
                AttrSpec::Var(_) => return Ok(None),
            };
            if view.schema.get(aid).cardinality != Cardinality::One {
                continue;
            }
            if let Term::Var(vv) = v {
                if vv == ev {
                    continue;
                }
            }
            by_evar.entry(*ev).or_default().push((c_idx, aid, v.clone()));
        }
    }

    // Pick a WideGroupSchema that covers >= 2 patterns sharing the same `e_var`,
    // provided no pattern in the first plan step is already a super-selective (<= 256) point lookup.
    if let Some(first_step) = plan.steps.first() {
        if matches!(first_step.index_choice, IndexChoice::AveExact | IndexChoice::EavPoint)
            && first_step.est_cost <= 256
        {
            return Ok(None);
        }
    }

    let mut chosen: Option<(Var, usize, usize, Vec<(usize, u32, usize, Term)>)> = None;
    for (ev, pats) in by_evar {
        if pats.len() < 2 {
            continue;
        }
        // Avoid duplicate aids in same group scan
        let mut seen_a = HashSet::new();
        if !pats.iter().all(|(_, aid, _)| seen_a.insert(*aid)) {
            continue;
        }
        for g in &view.manifest.wide_groups {
            if !view.manifest.wide_chunks.iter().any(|wc| wc.group_id == g.group_id) {
                continue;
            }
            if !g.attr_ids.iter().all(|&aid| view.schema.get(aid).cardinality == Cardinality::One) {
                continue;
            }
            let mut mapped = Vec::with_capacity(pats.len());
            let mut all_ok = true;
            for (c_idx, aid, v_term) in &pats {
                if let Some(col_pos) = g.attr_ids.iter().position(|&x| x == *aid) {
                    mapped.push((*c_idx, *aid, col_pos + 1, v_term.clone()));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                chosen = Some((ev, g.group_id as usize, g.attr_ids.len() + 1, mapped));
                break;
            }
        }
        if chosen.is_some() {
            break;
        }
    }

    let Some((e_var, gid, expected_cols, mapped)) = chosen else {
        return Ok(None);
    };

    let mut out_vars = vec![e_var];
    let mut const_filters: Vec<(usize, PreEncodedConst)> = Vec::new();
    let mut var_cols: Vec<(usize, Var)> = Vec::new();
    let mut eq_var_checks: Vec<(usize, usize)> = Vec::new();
    let mut consumed = HashSet::new();

    for (c_idx, aid, wcol, v_term) in &mapped {
        consumed.insert(*c_idx);
        if let Some(t) = view.telemetry {
            t.record_eav_read(*aid);
        }
        match v_term {
            Term::Const(qv) => {
                const_filters.push((*wcol, PreEncodedConst::new(view, qv)?));
            }
            Term::Var(vv) => {
                if let Some(existing_out_pos) = out_vars.iter().position(|x| x == vv) {
                    eq_var_checks.push((*wcol, existing_out_pos));
                } else {
                    out_vars.push(*vv);
                    var_cols.push((*wcol, *vv));
                }
            }
            Term::Wildcard => {}
        }
    }
    let _ = &var_cols;
    let out_w = out_vars.len();
    let mut out_data = Vec::new();
    let mut out_rows = 0usize;

    for wc in &view.manifest.wide_chunks {
        if wc.group_id as usize != gid {
            continue;
        }
        let buf = view
            .storage
            .read_pages_contiguous(wc.page_id, wc.byte_len as usize)?;
        let cols = decode_wide_chunk(&buf, expected_cols)
            .ok_or_else(|| SlateError::CorruptState("corrupt wide chunk".into()))?;
        if cols.is_empty() {
            continue;
        }
        let nrows = cols[0].len();
        'row_loop: for r in 0..nrows {
            for (wcol, pre) in &const_filters {
                if !pre.matches_db(&view.store.arena, cols[*wcol][r]) {
                    continue 'row_loop;
                }
            }
            let eraw = view.encode_eid_raw(cols[0][r]).unwrap_or(0);
            for &(wcol, existing_pos) in &eq_var_checks {
                let cmp_raw = if existing_pos == 0 {
                    eraw
                } else {
                    let prev_wcol = var_cols[existing_pos - 1].0;
                    cols[prev_wcol][r]
                };
                if !raw_vals_equal(view, cols[wcol][r], cmp_raw) {
                    continue 'row_loop;
                }
            }
            out_data.push(eraw);
            for &(wcol, _) in &var_cols {
                out_data.push(cols[wcol][r]);
            }
            out_rows += 1;
        }
    }

    Ok(Some((
        Relation {
            vars: out_vars,
            width: out_w,
            num_rows: out_rows,
            data: out_data,
            distinct: false,
        },
        consumed,
    )))
}

fn eval_planned_clauses_inner_body<S: Storage>(
    view: &DbView<'_, S>,
    clauses: &[WhereClause],
    plan: &QueryPlan,
    initial: Option<Relation>,
    derived: &DerivedRelMap,
    delta_override: Option<(usize, &[Vec<u64>])>,
    final_live_vars: Option<&HashSet<Var>>,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    let mut rel = initial.unwrap_or_else(Relation::unit);
    if rel.is_empty() {
        return Ok(rel);
    }

    let mut consumed_clauses: HashSet<usize> = HashSet::new();
    if rel.vars.is_empty()
        && delta_override.is_none()
        && view.columnar_fresh
        && !view.manifest.wide_chunks.is_empty()
    {
        if let Some((wide_rel, used)) = try_wide_chunk_scan(view, clauses, plan)? {
            rel = wide_rel;
            consumed_clauses = used;
            if rel.is_empty() {
                return Ok(rel);
            }
        }
    }

    let n_steps = plan.steps.len();
    let needed_after: Vec<HashSet<Var>> = if let Some(flive) = final_live_vars {
        let mut v = vec![flive.clone(); n_steps];
        if n_steps > 1 {
            let mut acc = flive.clone();
            for s in (0..n_steps - 1).rev() {
                let next_c = &clauses[plan.steps[s + 1].clause_idx];
                let mut cv = Vec::new();
                collect_clause_vars(next_c, &mut cv);
                for x in cv {
                    acc.insert(x);
                }
                v[s] = acc.clone();
            }
        }
        v
    } else {
        Vec::new()
    };

    for (s_idx, step) in plan.steps.iter().enumerate() {
        if rel.is_empty() {
            break;
        }
        let c_idx = step.clause_idx;
        if consumed_clauses.contains(&c_idx) {
            continue;
        }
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
                    &mut scratch.flat_hash,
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
                    rel.retain_rows(|row| {
                        enc.iter().any(|(_, _, qv)| vals_equal_with_const(view, row[col], qv).unwrap_or(false))
                    });
                } else {
                    let old_w = rel.width;
                    let new_w = old_w + 1;
                    let inline_cnt = enc.iter().filter(|(opt, _, _)| opt.is_none()).count();
                    let mut next_data = Vec::with_capacity(rel.num_rows * inline_cnt.max(1) * new_w);
                    for r in 0..rel.num_rows {
                        let row = rel.row(r);
                        for (opt, raw, _) in &enc {
                            if opt.is_none() {
                                next_data.extend_from_slice(row);
                                next_data.push(*raw);
                            }
                        }
                    }
                    rel.vars.push(*var);
                    rel.width = new_w;
                    rel.num_rows = next_data.len() / new_w;
                    rel.data = next_data;
                    rel.distinct = false;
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
                rel = eval_rule_call(view, rel, args, tups_slice, &mut scratch.flat_hash)?;
            }
        }
        if let Some(live_set) = needed_after.get(s_idx) {
            if !rel.is_empty() && rel.vars.iter().any(|v| !live_set.contains(v)) {
                rel = project_and_dedup(view, rel, live_set, &mut scratch.flat_hash);
            }
        }
    }
    Ok(rel)
}

fn project_and_dedup<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    live_set: &HashSet<Var>,
    flat_hash: &mut FlatHashIndex,
) -> Relation {
    let mut keep_cols = Vec::with_capacity(rel.vars.len());
    let mut out_vars = Vec::with_capacity(rel.vars.len());
    for (i, &v) in rel.vars.iter().enumerate() {
        if live_set.contains(&v) {
            keep_cols.push(i);
            out_vars.push(v);
        }
    }
    let out_w = keep_cols.len();
    if out_w == 0 {
        return Relation {
            vars: Vec::new(),
            width: 0,
            num_rows: if rel.is_empty() { 0 } else { 1 },
            data: Vec::new(),
            distinct: true,
        };
    }
    if rel.is_empty() {
        return Relation::empty(out_vars);
    }

    flat_hash.reset(rel.num_rows);
    let mut out_data = Vec::with_capacity(rel.num_rows.min(1024) * out_w);
    let mut out_rows = 0usize;

    for r in 0..rel.num_rows {
        let row = rel.row(r);
        let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
        for &c in &keep_cols {
            h = h.rotate_left(13) ^ hash_key_for_raw(view, row[c]);
        }
        let mut dup = false;
        let mut cur = flat_hash.head(h);
        while cur != u32::MAX {
            let ci = cur as usize;
            if flat_hash.hashes[ci] == h {
                let prev = &out_data[ci * out_w..(ci + 1) * out_w];
                if keep_cols.iter().enumerate().all(|(k, &c)| raw_vals_equal(view, prev[k], row[c])) {
                    dup = true;
                    break;
                }
            }
            cur = flat_hash.next[ci];
        }
        if !dup {
            for &c in &keep_cols {
                out_data.push(row[c]);
            }
            flat_hash.insert(out_rows, h);
            out_rows += 1;
        }
    }
    Relation {
        vars: out_vars,
        width: out_w,
        num_rows: out_rows,
        data: out_data,
        distinct: true,
    }
}

fn eval_pattern_step<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    e_term: &Term,
    a_spec: &AttrSpec,
    v_term: &Term,
    choice: IndexChoice,
    ave_range: Option<&AveRangeHint>,
    flat_hash: &mut FlatHashIndex,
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
            } else if view.manifest.auto_demoted_ave.contains(&aid) {
                if let Some(t) = view.telemetry {
                    t.record_ave_read(aid);
                    t.record_ave_point_read(aid);
                }
            }
        }
    }

    // Build candidate relation from single zero-alloc index visitor, then hash-join with `rel`
    let mut cand_vars: Vec<Var> = Vec::new();
    let e_var = match e_term { Term::Var(ev) => Some(*ev), _ => None };
    let a_var = match a_spec { AttrSpec::Var(av) => Some(*av), _ => None };
    let v_var = match v_term { Term::Var(vv) => Some(*vv), _ => None };
    if let Some(ev) = e_var { cand_vars.push(ev); }
    if let Some(av) = a_var { if !cand_vars.contains(&av) { cand_vars.push(av); } }
    if let Some(vv) = v_var { if !cand_vars.contains(&vv) { cand_vars.push(vv); } }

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

    let cand_w = cand_vars.len();
    let mut cand_data: Vec<u64> = Vec::new();
    let mut cand_rows_cnt = 0usize;
    let same_ev = e_var.is_some() && e_var == v_var;
    let same_av = a_var.is_some() && a_var == v_var;
    let same_ea = e_var.is_some() && e_var == a_var;
    // Map cand_vars positions (0..cand_w <= 3)
    let mut pos_kind = [0u8; 3]; // 0=e, 1=a, 2=v
    for (idx, &cv) in cand_vars.iter().enumerate() {
        pos_kind[idx] = if Some(cv) == e_var { 0 } else if Some(cv) == a_var { 1 } else { 2 };
    }

    let mut push_match = |e: u64, a: u32, v: u64| {
        if let Some(ec) = e_const_id {
            if e != ec { return; }
        }
        if let Some(aid) = fixed_aid {
            if a != aid { return; }
        }
        if let Some(ref pre) = v_pre {
            if !pre.matches_db(&view.store.arena, v) {
                return;
            }
        }
        let eraw = view.encode_eid_raw(e).unwrap_or(0);
        let araw = encode_i48(a as i64).raw;
        if same_ev && eraw != v {
            return;
        }
        if same_ea && eraw != araw {
            return;
        }
        if same_av && araw != v {
            return;
        }
        for i in 0..cand_w {
            let w = match pos_kind[i] {
                0 => eraw,
                1 => araw,
                _ => v,
            };
            cand_data.push(w);
        }
        cand_rows_cnt += 1;
    };

    match choice {
        IndexChoice::EavPoint | IndexChoice::EavEntity => {
            if let Some(eid) = e_const_id {
                view.visit_eav(eid, fixed_aid, |e, a, v| {
                    push_match(e, a, v);
                    true
                })?;
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v);
                }
            }
        }
        IndexChoice::AveExact => {
            if let (Some(aid), Term::Const(qv)) = (fixed_aid, v_term) {
                if view.schema.get(aid).noindex {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                        t.record_ave_point_read(aid);
                    }
                    for ent in view.scan_all_eav()? {
                        push_match(ent.e, ent.a, ent.v);
                    }
                } else {
                    if e_const_id.is_none()
                        && a_var.is_none()
                        && e_var.is_some()
                        && v_var.is_none()
                        && !same_ev
                        && !same_ea
                        && !same_av
                    {
                        if let (Some(pre), Some(roaring)) = (v_pre.as_ref(), view.roaring) {
                            if let Some(bm) = roaring.lookup_exact(aid, &pre.key16.bytes) {
                                if let Some(t) = view.telemetry {
                                    t.record_ave_read(aid);
                                    t.record_ave_point_read(aid);
                                }
                                let eids = bm.to_vec_u32();
                                cand_data.reserve(eids.len());
                                for eid in eids {
                                    cand_data.push(view.encode_eid_raw(eid as u64).unwrap_or(0));
                                }
                                cand_rows_cnt = cand_data.len();
                                let cand = Relation {
                                    vars: cand_vars,
                                    width: cand_w,
                                    num_rows: cand_rows_cnt,
                                    data: cand_data,
                                    distinct: true,
                                };
                                if rel.vars.is_empty() && rel.num_rows == 1 {
                                    return Ok(cand);
                                }
                                return Ok(hash_join(view, rel, cand, flat_hash));
                            }
                        }
                    }
                    if let Some(k) = query_val_to_key16(qv) {
                        view.visit_ave_range(aid, &k, &k, |a, _k16, e, v| {
                            push_match(e, a, v);
                            true
                        })?;
                    } else {
                        view.visit_ave_attr(aid, |a, _k16, e, v| {
                            push_match(e, a, v);
                            true
                        })?;
                    }
                }
            } else if let Some(aid) = fixed_aid {
                if view.schema.get(aid).noindex {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for ent in view.scan_all_eav()? {
                        push_match(ent.e, ent.a, ent.v);
                    }
                } else {
                    view.visit_ave_attr(aid, |a, _k16, e, v| {
                        push_match(e, a, v);
                        true
                    })?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v);
                }
            }
        }
        IndexChoice::AveRange => {
            if let (Some(aid), Some(rh)) = (fixed_aid, ave_range) {
                if view.schema.get(aid).noindex {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for ent in view.scan_all_eav()? {
                        push_match(ent.e, ent.a, ent.v);
                    }
                } else if let Some(ref pref) = rh.prefix_str {
                    if pref.len() >= LONG_KEY_MIN_LEN {
                        if let Some(t) = view.telemetry {
                            t.record_ave_read(aid);
                        }
                        let hits = view.manifest.long_keys.scan_prefix(
                            aid,
                            RANK_STR,
                            pref.as_bytes(),
                            usize::MAX,
                        );
                        for (e, v, _full_bytes) in hits {
                            push_match(e, aid, v);
                        }
                    } else {
                        view.visit_ave_range(aid, &rh.lo_k, &rh.hi_k, |a, _k16, e, v| {
                            push_match(e, a, v);
                            true
                        })?;
                    }
                } else if view.columnar_fresh
                    && e_const_id.is_none()
                    && view.manifest.columnar_segments.iter().any(|s| s.aid == aid)
                {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for seg in &view.manifest.columnar_segments {
                        if seg.aid != aid {
                            continue;
                        }
                        if cmp_key16(&seg.max_k, &rh.lo_k) < 0 || cmp_key16(&seg.min_k, &rh.hi_k) > 0 {
                            continue;
                        }
                        let buf = view
                            .storage
                            .read_pages_contiguous(seg.page_id, seg.byte_len as usize)?;
                        let (es, vs) = decode_columnar_segment(&buf)
                            .ok_or_else(|| SlateError::CorruptState("corrupt columnar segment".into()))?;
                        for i in 0..es.len() {
                            push_match(es[i], aid, vs[i]);
                        }
                    }
                } else {
                    view.visit_ave_range(aid, &rh.lo_k, &rh.hi_k, |a, _k16, e, v| {
                        push_match(e, a, v);
                        true
                    })?;
                }
            } else if let Some(aid) = fixed_aid {
                if view.schema.get(aid).noindex {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for ent in view.scan_all_eav()? {
                        push_match(ent.e, ent.a, ent.v);
                    }
                } else {
                    view.visit_ave_attr(aid, |a, _k16, e, v| {
                        push_match(e, a, v);
                        true
                    })?;
                }
            }
        }
        IndexChoice::AveAttr => {
            if let Some(aid) = fixed_aid {
                if view.schema.get(aid).noindex {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for ent in view.scan_all_eav()? {
                        push_match(ent.e, ent.a, ent.v);
                    }
                } else if view.columnar_fresh
                    && e_const_id.is_none()
                    && view.manifest.columnar_segments.iter().any(|s| s.aid == aid)
                {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                    }
                    for seg in &view.manifest.columnar_segments {
                        if seg.aid != aid {
                            continue;
                        }
                        let buf = view
                            .storage
                            .read_pages_contiguous(seg.page_id, seg.byte_len as usize)?;
                        let (es, vs) = decode_columnar_segment(&buf)
                            .ok_or_else(|| SlateError::CorruptState("corrupt columnar segment".into()))?;
                        for i in 0..es.len() {
                            push_match(es[i], aid, vs[i]);
                        }
                    }
                } else {
                    view.visit_ave_attr(aid, |a, _k16, e, v| {
                        push_match(e, a, v);
                        true
                    })?;
                }
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v);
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
                view.visit_vae(vr, fixed_aid, |v_ref, a, e| {
                    let vraw = view.encode_eid_raw(v_ref).unwrap_or(0);
                    push_match(e, a, vraw);
                    true
                })?;
            } else {
                for ent in view.scan_all_eav()? {
                    push_match(ent.e, ent.a, ent.v);
                }
            }
        }
        IndexChoice::FullScan => {
            if let Some(aid) = fixed_aid {
                if e_const_id.is_none() && !matches!(v_term, Term::Wildcard) {
                    if let Some(t) = view.telemetry {
                        t.record_ave_read(aid);
                        if matches!(v_term, Term::Const(_)) || v_col.is_some() {
                            t.record_ave_point_read(aid);
                        }
                    }
                }
            }
            for ent in view.scan_all_eav()? {
                push_match(ent.e, ent.a, ent.v);
            }
        }
    }

    let _ = a_col;
    let cand = Relation {
        vars: cand_vars,
        width: cand_w,
        num_rows: cand_rows_cnt,
        data: cand_data,
        distinct: true,
    };
    if rel.vars.is_empty() && rel.num_rows == 1 {
        return Ok(cand);
    }
    Ok(hash_join(view, rel, cand, flat_hash))
}

const MORSEL_PARALLEL_MIN_ROWS: usize = 16384;

#[inline]
fn morsel_threads(rows: usize) -> usize {
    if rows < MORSEL_PARALLEL_MIN_ROWS {
        return 1;
    }
    let avail = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    avail.min(8).min((rows + 8191) / 8192).max(1)
}

fn index_nested_loop_e_slice<S: Storage>(
    view: &DbView<'_, S>,
    data_slice: &[u64],
    in_w: usize,
    e_col: usize,
    fixed_aid: Option<u32>,
    a_col: Option<usize>,
    v_col: Option<usize>,
    v_pre: Option<&PreEncodedConst>,
    a_new: bool,
    v_new: bool,
    same_new_av: bool,
    semi_only: bool,
) -> Result<(Vec<u64>, usize), SlateError> {
    let n_rows = if in_w == 0 { 0 } else { data_slice.len() / in_w };
    let out_w = in_w + usize::from(a_new) + usize::from(v_new);
    let mut out_data = Vec::with_capacity(n_rows * out_w);
    let mut out_rows = 0usize;
    let mut last_eid: Option<u64> = None;
    let mut last_ents: Vec<(u32, u64)> = Vec::new();

    for r in 0..n_rows {
        let row = &data_slice[r * in_w..(r + 1) * in_w];
        let eraw = row[e_col];
        let eid = match view.decode_eid_raw(eraw) {
            Some(id) => id,
            None => continue,
        };

        if last_eid == Some(eid) {
            for &(ea, ev) in &last_ents {
                if let Some(ac) = a_col {
                    if row[ac] != encode_i48(ea as i64).raw { continue; }
                }
                if let Some(vc) = v_col {
                    if !raw_vals_equal(view, row[vc], ev) { continue; }
                }
                if let Some(pre) = v_pre {
                    if !pre.matches_db(&view.store.arena, ev) { continue; }
                }
                if same_new_av && !raw_vals_equal(view, encode_i48(ea as i64).raw, ev) {
                    continue;
                }
                out_data.extend_from_slice(row);
                if a_new { out_data.push(encode_i48(ea as i64).raw); }
                if v_new { out_data.push(ev); }
                out_rows += 1;
                if semi_only {
                    break;
                }
            }
            continue;
        }

        last_ents.clear();
        last_eid = Some(eid);
        view.visit_eav(eid, fixed_aid, |_, ea, ev| {
            last_ents.push((ea, ev));
            if let Some(ac) = a_col {
                if row[ac] != encode_i48(ea as i64).raw { return true; }
            }
            if let Some(vc) = v_col {
                if !raw_vals_equal(view, row[vc], ev) { return true; }
            }
            if let Some(pre) = v_pre {
                if !pre.matches_db(&view.store.arena, ev) { return true; }
            }
            if same_new_av && !raw_vals_equal(view, encode_i48(ea as i64).raw, ev) {
                return true;
            }
            out_data.extend_from_slice(row);
            if a_new { out_data.push(encode_i48(ea as i64).raw); }
            if v_new { out_data.push(ev); }
            out_rows += 1;
            if semi_only {
                return false;
            }
            true
        })?;
    }
    Ok((out_data, out_rows))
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

    let out_w = out_vars.len();
    let v_pre = match v_term {
        Term::Const(qv) => Some(PreEncodedConst::new(view, qv)?),
        _ => None,
    };
    if let Some(aid) = fixed_aid {
        if (v_pre.is_some() || v_col.is_some()) && view.manifest.auto_demoted_ave.contains(&aid) {
            if let Some(t) = view.telemetry {
                t.record_ave_read(aid);
                t.record_ave_point_read(aid);
            }
        }
    }
    let same_new_av = match (a_spec, v_term) {
        (AttrSpec::Var(av), Term::Var(vv)) => av == vv && a_new.is_some(),
        _ => false,
    };
    let semi_only = a_new.is_none() && v_new.is_none();

    // Roaring Bitmap O(1) semi-join filter for bound `?e` + low-cardinality `(aid, const_val)`
    if semi_only && a_col.is_none() && v_col.is_none() {
        if let (Some(aid), Some(ref pre), Some(roaring)) = (fixed_aid, v_pre.as_ref(), view.roaring) {
            if let Some(bm) = roaring.lookup_exact(aid, &pre.key16.bytes) {
                let mut out_rel = rel;
                out_rel.retain_rows(|row| {
                    view.decode_eid_raw(row[e_col])
                        .map_or(false, |eid| eid <= u32::MAX as u64 && bm.contains(eid as u32))
                });
                return Ok(out_rel);
            }
        }
    }

    let n_threads = if rel.width > 0 { morsel_threads(rel.num_rows) } else { 1 };
    let (out_data, out_rows) = if n_threads <= 1 {
        index_nested_loop_e_slice(
            view,
            &rel.data,
            rel.width,
            e_col,
            fixed_aid,
            a_col,
            v_col,
            v_pre.as_ref(),
            a_new.is_some(),
            v_new.is_some(),
            same_new_av,
            semi_only,
        )?
    } else {
        let rows_per = (rel.num_rows + n_threads - 1) / n_threads;
        let in_w = rel.width;
        let v_pre_ref = v_pre.as_ref();
        let a_new_flag = a_new.is_some();
        let v_new_flag = v_new.is_some();
        let mut results: Vec<Result<(Vec<u64>, usize), SlateError>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in rel.data.chunks(rows_per * in_w) {
                handles.push(s.spawn(move || {
                    index_nested_loop_e_slice(
                        view,
                        chunk,
                        in_w,
                        e_col,
                        fixed_aid,
                        a_col,
                        v_col,
                        v_pre_ref,
                        a_new_flag,
                        v_new_flag,
                        same_new_av,
                        semi_only,
                    )
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut total_rows = 0usize;
        let mut total_words = 0usize;
        for r in &results {
            if let Ok((d, c)) = r {
                total_rows += *c;
                total_words += d.len();
            }
        }
        let mut merged = Vec::with_capacity(total_words);
        for r in results.drain(..) {
            let (d, _) = r?;
            merged.extend_from_slice(&d);
        }
        (merged, total_rows)
    };

    Ok(Relation {
        vars: out_vars,
        width: out_w,
        num_rows: out_rows,
        data: out_data,
        distinct: rel.distinct,
    })
}

fn index_nested_loop_v_slice<S: Storage>(
    view: &DbView<'_, S>,
    data_slice: &[u64],
    in_w: usize,
    v_col: usize,
    e_const_id: Option<u64>,
    e_col: Option<usize>,
    e_new: bool,
    aid: u32,
    is_ref: bool,
    has_ave: bool,
) -> Result<(Vec<u64>, usize), SlateError> {
    let n_rows = if in_w == 0 { 0 } else { data_slice.len() / in_w };
    let out_w = in_w + usize::from(e_new);
    let mut out_data = Vec::with_capacity(n_rows * out_w);
    let mut out_rows = 0usize;
    let mut cached_eids: Vec<u64> = Vec::new();
    let mut lookup_cache: HashMap<u64, (usize, usize)> = HashMap::new();

    for r in 0..n_rows {
        let row = &data_slice[r * in_w..(r + 1) * in_w];
        let vraw = row[v_col];
        let (start, len) = if let Some(&span) = lookup_cache.get(&vraw) {
            span
        } else {
            let s = cached_eids.len();
            if is_ref {
                if let Some(vr) = view.decode_eid_raw(vraw) {
                    view.visit_vae(vr, Some(aid), |_, _, e| {
                        cached_eids.push(e);
                        true
                    })?;
                }
            } else if has_ave {
                let k = val64_to_key16(&view.store.arena, 0, Val64 { raw: vraw });
                view.visit_ave_range(aid, &k, &k, |_, _, e, v| {
                    if raw_vals_equal(view, v, vraw) {
                        cached_eids.push(e);
                    }
                    true
                })?;
            }
            let span = (s, cached_eids.len() - s);
            lookup_cache.insert(vraw, span);
            span
        };
        for &eid in &cached_eids[start..start + len] {
            if let Some(ec) = e_const_id {
                if eid != ec { continue; }
            }
            let eraw = view.encode_eid_raw(eid).unwrap_or(0);
            if let Some(ec) = e_col {
                if row[ec] != eraw { continue; }
            }
            out_data.extend_from_slice(row);
            if e_new {
                out_data.push(eraw);
            }
            out_rows += 1;
        }
    }
    Ok((out_data, out_rows))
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

    let out_w = out_vars.len();
    let n_threads = if rel.width > 0 { morsel_threads(rel.num_rows) } else { 1 };
    let (out_data, out_rows) = if n_threads <= 1 {
        index_nested_loop_v_slice(
            view,
            &rel.data,
            rel.width,
            v_col,
            e_const_id,
            e_col,
            e_new.is_some(),
            aid,
            is_ref,
            has_ave,
        )?
    } else {
        let rows_per = (rel.num_rows + n_threads - 1) / n_threads;
        let in_w = rel.width;
        let e_new_flag = e_new.is_some();
        let mut results: Vec<Result<(Vec<u64>, usize), SlateError>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in rel.data.chunks(rows_per * in_w) {
                handles.push(s.spawn(move || {
                    index_nested_loop_v_slice(
                        view,
                        chunk,
                        in_w,
                        v_col,
                        e_const_id,
                        e_col,
                        e_new_flag,
                        aid,
                        is_ref,
                        has_ave,
                    )
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut total_rows = 0usize;
        let mut total_words = 0usize;
        for r in &results {
            if let Ok((d, c)) = r {
                total_rows += *c;
                total_words += d.len();
            }
        }
        let mut merged = Vec::with_capacity(total_words);
        for r in results.drain(..) {
            let (d, _) = r?;
            merged.extend_from_slice(&d);
        }
        (merged, total_rows)
    };

    Ok(Relation {
        vars: out_vars,
        width: out_w,
        num_rows: out_rows,
        data: out_data,
        distinct: rel.distinct,
    })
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
    flat_hash: &mut FlatHashIndex,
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
    let out_w = out_vars.len();
    let distinct = left.distinct && right.distinct;

    if left.is_empty() || right.is_empty() {
        return Relation::empty(out_vars);
    }

    if shared.is_empty() {
        let mut out_data = Vec::with_capacity(left.num_rows * right.num_rows * out_w);
        for l_idx in 0..left.num_rows {
            let lr = left.row(l_idx);
            for r_idx in 0..right.num_rows {
                let rr = right.row(r_idx);
                out_data.extend_from_slice(lr);
                for &ri in &right_only {
                    out_data.push(rr[ri]);
                }
            }
        }
        return Relation {
            vars: out_vars,
            width: out_w,
            num_rows: left.num_rows * right.num_rows,
            data: out_data,
            distinct,
        };
    }

    let (li0, ri0) = shared[0];
    flat_hash.reset(right.num_rows);
    for r_idx in 0..right.num_rows {
        let key = hash_key_for_raw(view, right.row(r_idx)[ri0]);
        flat_hash.insert(r_idx, key);
    }

    let n_threads = if left.width > 0 && left.num_rows >= 4096 {
        morsel_threads(left.num_rows)
    } else {
        1
    };

    let (out_data, out_rows) = if n_threads <= 1 {
        let mut out_data = Vec::new();
        let mut out_rows = 0usize;
        for l_idx in 0..left.num_rows {
            let lr = left.row(l_idx);
            let key = hash_key_for_raw(view, lr[li0]);
            let mut cur = flat_hash.head(key);
            while cur != u32::MAX {
                let r_idx = cur as usize;
                if flat_hash.hashes[r_idx] == key {
                    let rr = right.row(r_idx);
                    if shared.iter().all(|&(li, ri)| raw_vals_equal(view, lr[li], rr[ri])) {
                        out_data.extend_from_slice(lr);
                        for &ri in &right_only {
                            out_data.push(rr[ri]);
                        }
                        out_rows += 1;
                    }
                }
                cur = flat_hash.next[r_idx];
            }
        }
        (out_data, out_rows)
    } else {
        let rows_per = (left.num_rows + n_threads - 1) / n_threads;
        let lw = left.width;
        let flat_ref: &FlatHashIndex = flat_hash;
        let right_ref = &right;
        let shared_ref = &shared;
        let right_only_ref = &right_only;
        let chunks: Vec<(Vec<u64>, usize)> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in left.data.chunks(rows_per * lw) {
                handles.push(s.spawn(move || {
                    let nrows = chunk.len() / lw;
                    let mut local_data = Vec::new();
                    let mut local_rows = 0usize;
                    for l_idx in 0..nrows {
                        let lr = &chunk[l_idx * lw..(l_idx + 1) * lw];
                        let key = hash_key_for_raw(view, lr[li0]);
                        let mut cur = flat_ref.head(key);
                        while cur != u32::MAX {
                            let r_idx = cur as usize;
                            if flat_ref.hashes[r_idx] == key {
                                let rr = right_ref.row(r_idx);
                                if shared_ref.iter().all(|&(li, ri)| raw_vals_equal(view, lr[li], rr[ri])) {
                                    local_data.extend_from_slice(lr);
                                    for &ri in right_only_ref {
                                        local_data.push(rr[ri]);
                                    }
                                    local_rows += 1;
                                }
                            }
                            cur = flat_ref.next[r_idx];
                        }
                    }
                    (local_data, local_rows)
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let total_rows: usize = chunks.iter().map(|c| c.1).sum();
        let total_words: usize = chunks.iter().map(|c| c.0.len()).sum();
        let mut merged = Vec::with_capacity(total_words);
        for (d, _) in chunks {
            merged.extend_from_slice(&d);
        }
        (merged, total_rows)
    };
    Relation {
        vars: out_vars,
        width: out_w,
        num_rows: out_rows,
        data: out_data,
        distinct,
    }
}

#[inline]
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
    let l_col = match lhs {
        Term::Var(v) => Some(rel.var_index(*v).ok_or_else(|| {
            SlateError::InvalidQuery(format!("unbound variable {:?} in predicate", v))
        })?),
        _ => None,
    };
    let r_col = match rhs {
        Term::Var(v) => Some(rel.var_index(*v).ok_or_else(|| {
            SlateError::InvalidQuery(format!("unbound variable {:?} in predicate", v))
        })?),
        _ => None,
    };
    let mut err: Option<SlateError> = None;
    rel.retain_rows(|row| {
        if err.is_some() {
            return false;
        }
        match eval_pred_row_cols(view, row, op, l_col, lhs, r_col, rhs, l_pre.as_ref(), r_pre.as_ref()) {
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

fn eval_pred_row_cols<S: Storage>(
    view: &DbView<'_, S>,
    row: &[u64],
    op: PredOp,
    l_col: Option<usize>,
    lhs: &Term,
    r_col: Option<usize>,
    rhs: &Term,
    l_pre: Option<&PreEncodedConst>,
    r_pre: Option<&PreEncodedConst>,
) -> Result<bool, SlateError> {
    let l_raw = l_col.map(|c| row[c]);
    let r_raw = r_col.map(|c| row[c]);

    match (l_raw, lhs, r_raw, rhs) {
        (Some(a), _, Some(b), _) => match op {
            PredOp::StrStartsWith => {
                let sa = view.read_str_val(a);
                let sb = view.read_str_val(b);
                Ok(matches!((sa, sb), (Some(x), Some(y)) if x.starts_with(y.as_str())))
            }
            PredOp::StrContains => {
                let sa = view.read_str_val(a);
                let sb = view.read_str_val(b);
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
                    Ok(view.read_str_val(a).map(|s| s.starts_with(pat.as_str())).unwrap_or(false))
                } else {
                    Ok(false)
                }
            }
            PredOp::StrContains => {
                if let QueryVal::Str(pat) = qv {
                    Ok(view.read_str_val(a).map(|s| s.contains(pat.as_str())).unwrap_or(false))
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

    let mut final_vars = rel.vars.clone();
    for &ov in &out_vars {
        if !final_vars.contains(&ov) {
            final_vars.push(ov);
        }
    }
    let final_w = final_vars.len();
    let mut union_data = Vec::new();
    let mut union_rows = 0usize;

    for br in branches {
        let br_rel = eval_clauses_with_rules(view, br, Some(rel.clone()), derived, None, scratch)?;
        let mut col_map = Vec::with_capacity(final_w);
        let mut ok = true;
        for tv in &final_vars {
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
        union_data.reserve(br_rel.num_rows * final_w);
        for r in 0..br_rel.num_rows {
            let row = br_rel.row(r);
            for &ci in &col_map {
                union_data.push(row[ci]);
            }
            union_rows += 1;
        }
    }

    Ok(Relation {
        vars: final_vars,
        width: final_w,
        num_rows: union_rows,
        data: union_data,
        distinct: false,
    })
}

fn eval_not<S: Storage>(
    view: &DbView<'_, S>,
    mut rel: Relation,
    inner: &[WhereClause],
    join_vars: Option<&[Var]>,
    derived: &DerivedRelMap,
    scratch: &mut QueryScratch,
) -> Result<Relation, SlateError> {
    if rel.is_empty() {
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
    let j_w = j_rel_vars.len();

    let mut sub_init = Relation::empty(j_rel_vars.clone());
    if j_w == 0 {
        sub_init.num_rows = 1;
    } else {
        scratch.flat_hash.reset(rel.num_rows);
        for r in 0..rel.num_rows {
            let row = rel.row(r);
            let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
            for &c in &j_cols {
                h = h.rotate_left(13) ^ hash_key_for_raw(view, row[c]);
            }
            let mut dup = false;
            let mut cur = scratch.flat_hash.head(h);
            while cur != u32::MAX {
                let ci = cur as usize;
                if scratch.flat_hash.hashes[ci] == h {
                    let prev = sub_init.row(ci);
                    if j_cols.iter().enumerate().all(|(k, &c)| raw_vals_equal(view, prev[k], row[c])) {
                        dup = true;
                        break;
                    }
                }
                cur = scratch.flat_hash.next[ci];
            }
            if !dup {
                for &c in &j_cols {
                    sub_init.data.push(row[c]);
                }
                scratch.flat_hash.insert(sub_init.num_rows, h);
                sub_init.num_rows += 1;
            }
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

    if matched.is_empty() {
        return Ok(rel);
    }

    if j_w == 0 {
        rel.data.clear();
        rel.num_rows = 0;
        return Ok(rel);
    }

    scratch.flat_hash.reset(matched.num_rows);
    for r in 0..matched.num_rows {
        let mr = matched.row(r);
        let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
        for &mc in &match_cols {
            h = h.rotate_left(13) ^ hash_key_for_raw(view, mr[mc]);
        }
        scratch.flat_hash.insert(r, h);
    }

    let flat_hash = &scratch.flat_hash;
    rel.retain_rows(|row| {
        let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
        for &lc in &j_cols {
            h = h.rotate_left(13) ^ hash_key_for_raw(view, row[lc]);
        }
        let mut cur = flat_hash.head(h);
        while cur != u32::MAX {
            let mi = cur as usize;
            if flat_hash.hashes[mi] == h {
                let mr = matched.row(mi);
                if j_cols
                    .iter()
                    .zip(match_cols.iter())
                    .all(|(&lc, &mc)| raw_vals_equal(view, row[lc], mr[mc]))
                {
                    return false;
                }
            }
            cur = flat_hash.next[mi];
        }
        true
    });
    Ok(rel)
}

fn eval_rule_call<S: Storage>(
    view: &DbView<'_, S>,
    rel: Relation,
    args: &[Term],
    tuples: &[Vec<u64>],
    flat_hash: &mut FlatHashIndex,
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
    let cand_w = cand_vars.len();
    let mut cand_data = Vec::new();
    let mut cand_rows = 0usize;
    let mut tmp_row = vec![0u64; cand_w];
    let mut seen = vec![false; cand_w];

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
        seen.fill(false);
        for &(ai, pos) in &arg_var_pos {
            if seen[pos] && !raw_vals_equal(view, tmp_row[pos], tup[ai]) {
                ok = false;
                break;
            }
            tmp_row[pos] = tup[ai];
            seen[pos] = true;
        }
        if ok {
            cand_data.extend_from_slice(&tmp_row);
            cand_rows += 1;
        }
    }

    let cand = Relation {
        vars: cand_vars,
        width: cand_w,
        num_rows: cand_rows,
        data: cand_data,
        distinct: false,
    };
    Ok(hash_join(view, rel, cand, flat_hash))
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

#[inline]
fn export_cached<S: Storage>(
    view: &DbView<'_, S>,
    raw: u64,
    out_store: &mut StrataStore,
    cache: &mut HashMap<u64, StrataRef>,
) -> Result<StrataRef, SlateError> {
    let v = Val64 { raw };
    if val_tag(v) != ValTag::Ref44 {
        return Ok(StrataRef { slot_base: 0, val: v });
    }
    if let Some(&r) = cache.get(&raw) {
        return Ok(r);
    }
    let r = view.export_val_full(v, out_store).ok_or(SlateError::ArenaFull)?;
    cache.insert(raw, r);
    Ok(r)
}

enum AggState {
    Count(i64),
    CountDistinct(Vec<u64>),
    Sum { isum: i128, fsum: f64, is_float: bool },
    Avg { sum: f64, cnt: usize },
    Min(Option<u64>),
    Max(Option<u64>),
}

impl AggState {
    fn new(expr: &FindExpr) -> Self {
        match expr {
            FindExpr::Count(_) => AggState::Count(0),
            FindExpr::CountDistinct(_) => AggState::CountDistinct(Vec::new()),
            FindExpr::Sum(_) => AggState::Sum { isum: 0, fsum: 0.0, is_float: false },
            FindExpr::Avg(_) => AggState::Avg { sum: 0.0, cnt: 0 },
            FindExpr::Min(_) => AggState::Min(None),
            FindExpr::Max(_) => AggState::Max(None),
            FindExpr::Var(_) => unreachable!(),
        }
    }

    #[inline]
    fn update<S: Storage>(&mut self, view: &DbView<'_, S>, raw: u64) {
        match self {
            AggState::Count(c) => *c += 1,
            AggState::CountDistinct(uniq) => {
                if !uniq.iter().any(|&u| raw_vals_equal(view, u, raw)) {
                    uniq.push(raw);
                }
            }
            AggState::Sum { isum, fsum, is_float } => {
                if val_tag(Val64 { raw }) == ValTag::F64 {
                    if !*is_float {
                        *fsum = *isum as f64;
                        *is_float = true;
                    }
                    *fsum += extract_numeric_f64(view, raw).unwrap_or(0.0);
                } else if *is_float {
                    *fsum += extract_numeric_f64(view, raw).unwrap_or(0.0);
                } else {
                    *isum += extract_numeric_i64(view, raw).unwrap_or(0) as i128;
                }
            }
            AggState::Avg { sum, cnt } => {
                if let Some(f) = extract_numeric_f64(view, raw) {
                    *sum += f;
                }
                *cnt += 1;
            }
            AggState::Min(best) => {
                *best = match *best {
                    None => Some(raw),
                    Some(b) => {
                        let vc = Val64 { raw };
                        let vb = Val64 { raw: b };
                        let kc = val64_to_key16(&view.store.arena, 0, vc);
                        let kb = val64_to_key16(&view.store.arena, 0, vb);
                        if cmp_val64_exact(&view.store.arena, 0, vc, &kc, 0, vb, &kb) < 0 {
                            Some(raw)
                        } else {
                            Some(b)
                        }
                    }
                };
            }
            AggState::Max(best) => {
                *best = match *best {
                    None => Some(raw),
                    Some(b) => {
                        let vc = Val64 { raw };
                        let vb = Val64 { raw: b };
                        let kc = val64_to_key16(&view.store.arena, 0, vc);
                        let kb = val64_to_key16(&view.store.arena, 0, vb);
                        if cmp_val64_exact(&view.store.arena, 0, vc, &kc, 0, vb, &kb) > 0 {
                            Some(raw)
                        } else {
                            Some(b)
                        }
                    }
                };
            }
        }
    }

    fn finish<S: Storage>(
        &self,
        view: &DbView<'_, S>,
        out_store: &mut StrataStore,
        export_cache: &mut HashMap<u64, StrataRef>,
    ) -> Result<StrataRef, SlateError> {
        match self {
            AggState::Count(c) => out_store.int(*c).ok_or(SlateError::ArenaFull),
            AggState::CountDistinct(uniq) => out_store.int(uniq.len() as i64).ok_or(SlateError::ArenaFull),
            AggState::Sum { isum, fsum, is_float } => {
                if *is_float {
                    Ok(StrataStore::f64(*fsum))
                } else {
                    out_store.int(*isum as i64).ok_or(SlateError::ArenaFull)
                }
            }
            AggState::Avg { sum, cnt } => {
                if *cnt == 0 {
                    Ok(StrataStore::nil())
                } else {
                    Ok(StrataStore::f64(*sum / (*cnt as f64)))
                }
            }
            AggState::Min(best) | AggState::Max(best) => match *best {
                Some(raw) => export_cached(view, raw, out_store, export_cache),
                None => Ok(StrataStore::nil()),
            },
        }
    }
}

fn eval_find_exprs<S: Storage>(
    view: &DbView<'_, S>,
    exprs: &[FindExpr],
    rel: &Relation,
    out_store: &mut StrataStore,
    flat_hash: &mut FlatHashIndex,
) -> Result<(usize, usize, Vec<StrataRef>), SlateError> {
    let has_agg = exprs.iter().any(|e| !matches!(e, FindExpr::Var(_)));
    let out_w = exprs.len();
    let mut export_cache: HashMap<u64, StrataRef> = HashMap::new();
    if !has_agg {
        if rel.is_empty() {
            return Ok((out_w, 0, Vec::new()));
        }
        let cols: Vec<usize> = exprs
            .iter()
            .map(|e| match e {
                FindExpr::Var(v) => rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery(format!("unbound var {:?}", v))),
                _ => unreachable!(),
            })
            .collect::<Result<Vec<_>, _>>()?;

        let mut covers_all = rel.distinct && cols.len() >= rel.vars.len();
        if covers_all {
            for vi in 0..rel.vars.len() {
                if !cols.contains(&vi) {
                    covers_all = false;
                    break;
                }
            }
        }

        if covers_all {
            let mut out_refs = Vec::with_capacity(rel.num_rows * out_w);
            for r_idx in 0..rel.num_rows {
                let row = rel.row(r_idx);
                for &c in &cols {
                    out_refs.push(export_cached(view, row[c], out_store, &mut export_cache)?);
                }
            }
            return Ok((out_w, rel.num_rows, out_refs));
        }

        flat_hash.reset(rel.num_rows);
        let mut kept_rows: Vec<usize> = Vec::with_capacity(rel.num_rows);
        let mut out_refs = Vec::with_capacity(rel.num_rows * out_w);
        for r_idx in 0..rel.num_rows {
            let row = rel.row(r_idx);
            let mut hk = 0x9E37_79B9_7F4A_7C15u64;
            for &c in &cols {
                hk = hk.rotate_left(13) ^ hash_key_for_raw(view, row[c]);
            }
            let mut dup = false;
            let mut cur = flat_hash.head(hk);
            while cur != u32::MAX {
                let ci = cur as usize;
                if flat_hash.hashes[ci] == hk {
                    let prev = rel.row(kept_rows[ci]);
                    if cols.iter().all(|&c| raw_vals_equal(view, prev[c], row[c])) {
                        dup = true;
                        break;
                    }
                }
                cur = flat_hash.next[ci];
            }
            if !dup {
                let k_idx = kept_rows.len();
                kept_rows.push(r_idx);
                flat_hash.insert(k_idx, hk);
                for &c in &cols {
                    out_refs.push(export_cached(view, row[c], out_store, &mut export_cache)?);
                }
            }
        }
        return Ok((out_w, kept_rows.len(), out_refs));
    }

    // Resolve group-by columns & aggregate slot descriptors once
    let mut group_cols: Vec<usize> = Vec::new();
    let mut agg_cols: Vec<usize> = Vec::new();
    let mut expr_map: Vec<(bool, usize)> = Vec::with_capacity(out_w); // (is_group, idx)
    for expr in exprs {
        match expr {
            FindExpr::Var(v) => {
                let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery(format!("unbound var {:?}", v)))?;
                let gi = group_cols.len();
                group_cols.push(c);
                expr_map.push((true, gi));
            }
            FindExpr::Count(v)
            | FindExpr::CountDistinct(v)
            | FindExpr::Sum(v)
            | FindExpr::Avg(v)
            | FindExpr::Min(v)
            | FindExpr::Max(v) => {
                let c = rel.var_index(*v).ok_or_else(|| SlateError::InvalidQuery("unbound agg var".into()))?;
                let ai = agg_cols.len();
                agg_cols.push(c);
                expr_map.push((false, ai));
            }
        }
    }

    let n_aggs = agg_cols.len();
    let agg_exprs: Vec<&FindExpr> = exprs.iter().filter(|e| !matches!(e, FindExpr::Var(_))).collect();

    // Fast path: ungrouped aggregation (1 output row, zero hashing)
    if group_cols.is_empty() {
        let mut states: Vec<AggState> = agg_exprs.iter().map(|e| AggState::new(e)).collect();
        for r_idx in 0..rel.num_rows {
            let row = rel.row(r_idx);
            for ai in 0..n_aggs {
                states[ai].update(view, row[agg_cols[ai]]);
            }
        }
        let mut out_refs = Vec::with_capacity(out_w);
        for &(_, ai) in &expr_map {
            out_refs.push(states[ai].finish(view, out_store, &mut export_cache)?);
        }
        return Ok((out_w, 1, out_refs));
    }

    // O(N) hash-grouped aggregation
    let gw = group_cols.len();
    flat_hash.reset(rel.num_rows.max(16));
    let mut gkeys: Vec<u64> = Vec::new();
    let mut gstates: Vec<AggState> = Vec::new();
    let mut num_groups = 0usize;

    for r_idx in 0..rel.num_rows {
        let row = rel.row(r_idx);
        let mut hk = 0x9E37_79B9_7F4A_7C15u64;
        for &gc in &group_cols {
            hk = hk.rotate_left(13) ^ hash_key_for_raw(view, row[gc]);
        }
        let mut found_g: Option<usize> = None;
        let mut cur = flat_hash.head(hk);
        while cur != u32::MAX {
            let gi = cur as usize;
            if flat_hash.hashes[gi] == hk {
                let prev = &gkeys[gi * gw..(gi + 1) * gw];
                if group_cols.iter().enumerate().all(|(k, &gc)| raw_vals_equal(view, prev[k], row[gc])) {
                    found_g = Some(gi);
                    break;
                }
            }
            cur = flat_hash.next[gi];
        }
        let gi = match found_g {
            Some(gi) => gi,
            None => {
                let gi = num_groups;
                num_groups += 1;
                for &gc in &group_cols {
                    gkeys.push(row[gc]);
                }
                for e in &agg_exprs {
                    gstates.push(AggState::new(e));
                }
                flat_hash.insert(gi, hk);
                gi
            }
        };
        let base = gi * n_aggs;
        for ai in 0..n_aggs {
            gstates[base + ai].update(view, row[agg_cols[ai]]);
        }
    }

    let mut out_refs = Vec::with_capacity(num_groups * out_w);
    for gi in 0..num_groups {
        for &(is_group, idx) in &expr_map {
            if is_group {
                let raw = gkeys[gi * gw + idx];
                out_refs.push(export_cached(view, raw, out_store, &mut export_cache)?);
            } else {
                out_refs.push(gstates[gi * n_aggs + idx].finish(view, out_store, &mut export_cache)?);
            }
        }
    }
    Ok((out_w, num_groups, out_refs))
}

fn project_and_export<S: Storage>(
    view: &DbView<'_, S>,
    query: &Query,
    rel: &Relation,
    flat_hash: &mut FlatHashIndex,
) -> Result<(StrataStore, StrataRef), SlateError> {
    let mut sorted_opt: Option<Relation> = None;
    if !query.order_by.is_empty() && !rel.is_empty() {
        let ord_cols: Vec<(usize, OrderDir)> = query
            .order_by
            .iter()
            .filter_map(|o| rel.var_index(o.var).map(|c| (c, o.dir)))
            .collect();
        let mut perm: Vec<usize> = (0..rel.num_rows).collect();
        perm.sort_by(|&ia, &ib| {
            let ra = rel.row(ia);
            let rb = rel.row(ib);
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
        let mut sdata = Vec::with_capacity(rel.data.len());
        for idx in perm {
            sdata.extend_from_slice(rel.row(idx));
        }
        sorted_opt = Some(Relation {
            vars: rel.vars.clone(),
            width: rel.width,
            num_rows: rel.num_rows,
            data: sdata,
            distinct: rel.distinct,
        });
    }
    let rel_ref = sorted_opt.as_ref().unwrap_or(rel);

    let mut out_store = StrataStore::new();
    match &query.find {
        FindSpec::Rel(exprs) => {
            let (w, n, flat_refs) = eval_find_exprs(view, exprs, rel_ref, &mut out_store, flat_hash)?;
            let start = query.offset.min(n);
            let end = match query.limit {
                Some(lim) => start.saturating_add(lim).min(n),
                None => n,
            };
            let mut vec_elems = Vec::with_capacity(end - start);
            for r in start..end {
                let slice = &flat_refs[r * w..(r + 1) * w];
                let tup = out_store.vec_from_slice(slice).ok_or(SlateError::ArenaFull)?;
                vec_elems.push(tup);
            }
            let root = out_store.vec_from_slice(&vec_elems).ok_or(SlateError::ArenaFull)?;
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Coll(expr) => {
            let (_w, n, flat_refs) = eval_find_exprs(view, std::slice::from_ref(expr), rel_ref, &mut out_store, flat_hash)?;
            let start = query.offset.min(n);
            let end = match query.limit {
                Some(lim) => start.saturating_add(lim).min(n),
                None => n,
            };
            let root = out_store.vec_from_slice(&flat_refs[start..end]).ok_or(SlateError::ArenaFull)?;
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Tuple(exprs) => {
            let (w, n, flat_refs) = eval_find_exprs(view, exprs, rel_ref, &mut out_store, flat_hash)?;
            let root = if n > 0 {
                out_store.vec_from_slice(&flat_refs[..w]).ok_or(SlateError::ArenaFull)?
            } else {
                StrataStore::nil()
            };
            out_store.freeze();
            Ok((out_store, root))
        }
        FindSpec::Scalar(expr) => {
            let (_w, n, flat_refs) = eval_find_exprs(view, std::slice::from_ref(expr), rel_ref, &mut out_store, flat_hash)?;
            let root = if n > 0 { flat_refs[0] } else { StrataStore::nil() };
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
