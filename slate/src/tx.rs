use std::collections::{HashMap, HashSet};
use strata::node::{header_kind, header_len, make_rel_ref, read_bytes_from_arena, resolve_rel_addr};
use strata::shape::SymbolTable;
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    KIND_BIN, KIND_I64, KIND_RECORD, KIND_SLICE_VIEW, KIND_STR, KIND_U64, KIND_VEC, Val64, ValTag,
    decode_ref44, val_tag,
};
use crate::arena_log::import_val_to_db;
use crate::blob::{
    BLOB_DEFAULT_CHUNK_SIZE, BLOB_INLINE_THRESHOLD, read_blob_ref_from_arena,
};
use crate::block::{AveEntry, EavEntry, OP_ASSERT, OP_RETRACT, VaeEntry};
use crate::collation::{cmp_val64_exact, val64_to_key16};
use crate::db::{
    SlateDb, SlateError, encode_i64_to_db, encode_u64_to_db, ensure_attr_id,
    extract_strata_record_fields,
};
use crate::schema::{Cardinality, UniqueMode};
use crate::storage::{Storage, WAL_HEADER_SIZE, wal_half_bounds};
use crate::wal::{WalDeltaRef, write_wal_delta_with_scratch};

#[derive(Clone, Debug)]
pub enum EntityArg {
    Id(u64),
    Temp(i64),
    Lookup { attr: String, val: Box<TxVal> },
}

impl EntityArg {
    pub fn lookup(attr: impl Into<String>, val: impl Into<TxVal>) -> Self {
        EntityArg::Lookup {
            attr: attr.into(),
            val: Box::new(val.into()),
        }
    }
}

#[derive(Clone, Debug)]
pub enum TxVal {
    Nil,
    Bool(bool),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    Bin(Vec<u8>),
    Ref(EntityArg),
}

impl From<bool> for TxVal {
    fn from(v: bool) -> Self { TxVal::Bool(v) }
}
impl From<i64> for TxVal {
    fn from(v: i64) -> Self { TxVal::Int(v) }
}
impl From<i32> for TxVal {
    fn from(v: i32) -> Self { TxVal::Int(v as i64) }
}
impl From<u64> for TxVal {
    fn from(v: u64) -> Self { TxVal::UInt(v) }
}
impl From<f64> for TxVal {
    fn from(v: f64) -> Self { TxVal::Float(v) }
}
impl From<&str> for TxVal {
    fn from(v: &str) -> Self { TxVal::Str(v.to_string()) }
}
impl From<String> for TxVal {
    fn from(v: String) -> Self { TxVal::Str(v) }
}
impl From<Vec<u8>> for TxVal {
    fn from(v: Vec<u8>) -> Self { TxVal::Bin(v) }
}

#[derive(Clone, Debug)]
pub enum TxOp {
    Assert { entity: EntityArg, attr: String, val: TxVal },
    Retract { entity: EntityArg, attr: String, val: TxVal },
    RetractAttr { entity: EntityArg, attr: String },
    RetractEntity { entity: EntityArg },
    RetractSecure { entity: EntityArg },
}

#[derive(Clone, Default, Debug)]
pub struct TxBuilder {
    pub ops: Vec<TxOp>,
}

impl TxBuilder {
    pub fn new() -> Self {
        Self { ops: Vec::new() }
    }

    pub fn assert(mut self, entity: EntityArg, attr: impl Into<String>, val: impl Into<TxVal>) -> Self {
        self.ops.push(TxOp::Assert {
            entity,
            attr: attr.into(),
            val: val.into(),
        });
        self
    }

    pub fn retract(mut self, entity: EntityArg, attr: impl Into<String>, val: impl Into<TxVal>) -> Self {
        self.ops.push(TxOp::Retract {
            entity,
            attr: attr.into(),
            val: val.into(),
        });
        self
    }

    pub fn retract_attr(mut self, entity: EntityArg, attr: impl Into<String>) -> Self {
        self.ops.push(TxOp::RetractAttr {
            entity,
            attr: attr.into(),
        });
        self
    }

    pub fn retract_entity(mut self, entity: EntityArg) -> Self {
        self.ops.push(TxOp::RetractEntity { entity });
        self
    }

    pub fn retract_secure(mut self, entity: EntityArg) -> Self {
        self.ops.push(TxOp::RetractSecure { entity });
        self
    }

    pub fn push_assert(&mut self, entity: EntityArg, attr: impl Into<String>, val: impl Into<TxVal>) {
        self.ops.push(TxOp::Assert {
            entity,
            attr: attr.into(),
            val: val.into(),
        });
    }
}

#[derive(Clone, Debug)]
pub struct TxReport {
    pub tempids: HashMap<i64, u64>,
    pub datoms_asserted: usize,
    pub datoms_retracted: usize,
    pub commit_seq: u64,
    pub scrubbed: bool,
}

fn compute_blob_root_hash(bytes: &[u8]) -> [u8; 32] {
    let mut root_input = Vec::new();
    for chunk in bytes.chunks(BLOB_DEFAULT_CHUNK_SIZE) {
        root_input.extend_from_slice(&strata::hash::blake3_hash(chunk));
    }
    root_input.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    strata::hash::blake3_hash(&root_input)
}

fn encode_tx_val_to_db<S: Storage>(
    db: &mut SlateDb<S>,
    v: &TxVal,
    temp_map: &mut HashMap<i64, u64>,
    fresh_eids: &mut HashSet<u64>,
) -> Result<Val64, SlateError> {
    match v {
        TxVal::Nil => Ok(strata::val64::val_nil()),
        TxVal::Bool(b) => Ok(strata::val64::val_bool(*b)),
        TxVal::Int(i) => encode_i64_to_db(&mut db.store, *i),
        TxVal::UInt(u) => encode_u64_to_db(&mut db.store, *u),
        TxVal::Float(f) => Ok(strata::val64::canonicalize_f64_bits(f.to_bits())),
        TxVal::Str(s) => db.encode_str_bytes_tiering(s.as_bytes()),
        TxVal::Bin(b) => db.encode_bin_bytes_tiering(b),
        TxVal::Ref(earg) => {
            let eid = resolve_entity_arg(db, earg, temp_map, fresh_eids, true)?;
            db.encode_eid_val(eid)
        }
    }
}

fn encode_tx_val_no_alloc_blob<S: Storage>(
    db: &mut SlateDb<S>,
    v: &TxVal,
    temp_map: &mut HashMap<i64, u64>,
    fresh_eids: &mut HashSet<u64>,
) -> Result<Option<Val64>, SlateError> {
    match v {
        TxVal::Str(s) if s.len() > BLOB_INLINE_THRESHOLD => {
            let rh = compute_blob_root_hash(s.as_bytes());
            if !db.manifest.blobs.blobs.contains_key(&rh) {
                return Ok(None);
            }
            let _ = rh;
            Ok(None)
        }
        TxVal::Bin(b) if b.len() > BLOB_INLINE_THRESHOLD => {
            let rh = compute_blob_root_hash(b);
            if !db.manifest.blobs.blobs.contains_key(&rh) {
                return Ok(None);
            }
            Ok(None)
        }
        _ => encode_tx_val_to_db(db, v, temp_map, fresh_eids).map(Some),
    }
}

fn find_entity_by_blob_val<S: Storage>(
    db: &SlateDb<S>,
    aid: u32,
    is_str: bool,
    bytes: &[u8],
) -> Result<Option<u64>, SlateError> {
    let rh = compute_blob_root_hash(bytes);
    if !db.manifest.blobs.blobs.contains_key(&rh) {
        return Ok(None);
    }
    let rank = if is_str {
        crate::collation::RANK_STR
    } else {
        crate::collation::RANK_BIN
    };
    let mut k16 = crate::collation::encode_bytes_key16(rank, &bytes[..bytes.len().min(16)]);
    if bytes.len() >= 15 {
        k16.bytes[15] = 15;
    }
    let entries = db.scan_ave_range(aid, &k16, &k16)?;
    for ent in entries {
        if let Some(br) = read_blob_ref_from_arena(&db.store.arena, 0, Val64 { raw: ent.v }) {
            if br.is_str == is_str && br.root_hash == rh {
                return Ok(Some(ent.e));
            }
        }
    }
    Ok(None)
}

fn resolve_entity_arg<S: Storage>(
    db: &mut SlateDb<S>,
    arg: &EntityArg,
    temp_map: &mut HashMap<i64, u64>,
    fresh_eids: &mut HashSet<u64>,
    alloc_if_missing: bool,
) -> Result<u64, SlateError> {
    match arg {
        EntityArg::Id(id) => Ok(*id),
        EntityArg::Temp(t) => {
            if let Some(&eid) = temp_map.get(t) {
                return Ok(eid);
            }
            if !alloc_if_missing {
                return Err(SlateError::MissingLookupRef { attr: format!("tempid({})", t) });
            }
            let eid = db.alloc_eid();
            temp_map.insert(*t, eid);
            fresh_eids.insert(eid);
            Ok(eid)
        }
        EntityArg::Lookup { attr, val } => {
            let aid = db.attr_id(attr).ok_or_else(|| SlateError::MissingLookupRef { attr: attr.clone() })?;
            match val.as_ref() {
                TxVal::Str(s) if s.len() > BLOB_INLINE_THRESHOLD => {
                    return find_entity_by_blob_val(db, aid, true, s.as_bytes())?
                        .ok_or_else(|| SlateError::MissingLookupRef { attr: attr.clone() });
                }
                TxVal::Bin(b) if b.len() > BLOB_INLINE_THRESHOLD => {
                    return find_entity_by_blob_val(db, aid, false, b)?
                        .ok_or_else(|| SlateError::MissingLookupRef { attr: attr.clone() });
                }
                _ => {}
            }
            let db_val = encode_tx_val_to_db(db, val, temp_map, fresh_eids)?;
            let hits = db.scan_ave_exact(aid, db_val)?;
            if let Some(first) = hits.first() {
                Ok(first.e)
            } else {
                Err(SlateError::MissingLookupRef { attr: attr.clone() })
            }
        }
    }
}

fn rollback_staged_allocs<S: Storage>(
    db: &mut SlateDb<S>,
    saved_next_eid: u64,
    saved_arena_len: usize,
    saved_sym_len: usize,
    saved_pending_blobs_len: usize,
) {
    db.superblock.next_eid = saved_next_eid;
    if db.pending_wal_blobs.len() > saved_pending_blobs_len {
        for b in db.pending_wal_blobs.drain(saved_pending_blobs_len..) {
            db.manifest.blobs.dec_ref(&b.root_hash, false);
        }
    }
    if db.store.arena.words.len() > saved_arena_len {
        db.store.arena.words.truncate(saved_arena_len);
    }
    if db.store.syms.symbols.len() > saved_sym_len {
        let kept: Vec<Vec<u8>> = db.store.syms.symbols[..saved_sym_len].to_vec();
        let mut new_syms = SymbolTable::new();
        for s in &kept {
            let _ = new_syms.intern(s);
        }
        db.store.syms = new_syms;
    }
}

impl<S: Storage> SlateDb<S> {
    pub fn transact(&mut self, tx: TxBuilder) -> Result<TxReport, SlateError> {
        let (report, eav_batch) = self.transact_staged(tx)?;
        if report.scrubbed {
            return Ok(TxReport {
                commit_seq: self.live_seq,
                ..report
            });
        }
        self.commit_wal_or_checkpoint(&eav_batch)?;
        Ok(TxReport {
            commit_seq: self.live_seq,
            ..report
        })
    }

    pub(crate) fn commit_wal_or_checkpoint(&mut self, eav_batch: &[EavEntry]) -> Result<(), SlateError> {
        if self.has_demoted_ave_with_reads() {
            let _ = self.self_drive_adaptive_ave()?;
        }
        let (wal_start, wal_cap) = wal_half_bounds(self.superblock.wal_pages, self.superblock.wal_epoch);
        let wal_rem_pages = wal_cap.saturating_sub(self.wal_cursor);
        let new_words = &self.store.arena.words[self.wal_arena_watermark..];
        let min_payload_bytes = 24 + new_words.len() * 8 + eav_batch.len() * 25;
        if min_payload_bytes + WAL_HEADER_SIZE > (wal_rem_pages as usize) * 4096 {
            self.live_seq += 1;
            self.flush_and_commit()?;
            return Ok(());
        }
        let delta = WalDeltaRef {
            new_syms: &self.store.syms.symbols[self.wal_sym_watermark..],
            new_schemas: &self.pending_wal_schemas,
            word_start: self.wal_arena_watermark as u64,
            new_words,
            eav_entries: eav_batch,
            new_blobs: &self.pending_wal_blobs,
        };
        match write_wal_delta_with_scratch(
            &mut self.storage,
            &mut self.wal_scratch,
            wal_start,
            self.wal_cursor,
            wal_rem_pages,
            self.superblock.wal_epoch,
            self.wal_seq + 1,
            self.last_wal_hash,
            self.superblock.next_eid,
            &delta,
        )? {
            Some((written_pages, frame_hash)) => {
                self.wal_cursor += written_pages as u64;
                self.wal_seq += 1;
                self.live_seq += 1;
                self.last_wal_hash = frame_hash;
                self.wal_arena_watermark = self.store.arena.words.len();
                self.wal_sym_watermark = self.store.syms.symbols.len();
                self.pending_wal_schemas.clear();
                self.pending_wal_blobs.clear();
                self.store.freeze();
            }
            None => {
                self.live_seq += 1;
                self.flush_and_commit()?;
            }
        }
        Ok(())
    }

    /// Stage a transaction batch into the sorted memtables without forcing an `fsync`.
    /// Call `flush_and_commit()` to persist and advance the superblock.
    pub fn transact_buffered(&mut self, tx: TxBuilder) -> Result<TxReport, SlateError> {
        let (report, _) = self.transact_staged(tx)?;
        Ok(report)
    }

    pub(crate) fn transact_staged(&mut self, tx: TxBuilder) -> Result<(TxReport, Vec<EavEntry>), SlateError> {
        let saved_next_eid = self.superblock.next_eid;
        let saved_arena_len = self.store.arena.words.len();
        let saved_sym_len = self.store.syms.symbols.len();
        let saved_pending_blobs_len = self.pending_wal_blobs.len();

        let res = self.transact_staged_inner(tx);
        if res.is_err() {
            rollback_staged_allocs(
                self,
                saved_next_eid,
                saved_arena_len,
                saved_sym_len,
                saved_pending_blobs_len,
            );
        }
        res
    }

    fn transact_staged_inner(&mut self, tx: TxBuilder) -> Result<(TxReport, Vec<EavEntry>), SlateError> {
        let mut temp_map: HashMap<i64, u64> = HashMap::new();
        let mut fresh_eids: HashSet<u64> = HashSet::new();
        // Cache disk/mem `scan_ave_exact` lookups from pre-pass so main pass doesn't re-scan.
        let mut unique_disk_cache: HashMap<(u32, u64), Option<u64>> = HashMap::new();

        // Pre-pass: only run if tx has any Temp entity arg AND schema has UniqueMode::Identity
        let has_temp = tx.ops.iter().any(|op| {
            matches!(op, TxOp::Assert { entity: EntityArg::Temp(_), .. })
        });
        if has_temp {
            for op in &tx.ops {
                if let TxOp::Assert { entity: EntityArg::Temp(tid), attr, val } = op {
                    if let Some(aid) = self.attr_id(attr) {
                        let sc = self.schema.get(aid);
                        if sc.unique == UniqueMode::Identity {
                            let db_val = encode_tx_val_to_db(self, val, &mut temp_map, &mut fresh_eids)?;
                            let hit_eid = if let Some(&cached) = unique_disk_cache.get(&(aid, db_val.raw)) {
                                cached
                            } else {
                                let first = self.find_first_ave_exact(aid, db_val)?;
                                unique_disk_cache.insert((aid, db_val.raw), first);
                                first
                            };
                            if let Some(he) = hit_eid {
                                temp_map.insert(*tid, he);
                            }
                        }
                    }
                }
            }
        }

        let mut eav_batch: Vec<EavEntry> = Vec::with_capacity(tx.ops.len());
        let mut ave_batch: Vec<AveEntry> = Vec::with_capacity(tx.ops.len());
        let mut vae_batch: Vec<VaeEntry> = Vec::new();
        let mut asserted = 0usize;
        let mut retracted = 0usize;
        let mut need_scrub = false;

        // Track in-batch `:one` overrides and `:unique` constraints (keyed by CollationKey16 bytes + exact check)
        let mut batch_unique: HashMap<(u32, [u8; 16]), Vec<(Val64, u64)>> = HashMap::new();
        let mut batch_one: HashMap<(u64, u32), Val64> = HashMap::with_capacity(tx.ops.len());
        let mut attr_cache: [(&str, u32); 8] = [("", 0); 8];
        let mut attr_cache_len = 0usize;

        for op in &tx.ops {
            match op {
                TxOp::Assert { entity, attr, val } => {
                    let aid = {
                        let mut hit = None;
                        for idx in 0..attr_cache_len {
                            if attr_cache[idx].0 == attr.as_str() {
                                hit = Some(attr_cache[idx].1);
                                break;
                            }
                        }
                        match hit {
                            Some(id) => id,
                            None => {
                                let id = ensure_attr_id(&mut self.store, attr)?;
                                if attr_cache_len < 8 {
                                    attr_cache[attr_cache_len] = (attr.as_str(), id);
                                    attr_cache_len += 1;
                                }
                                id
                            }
                        }
                    };
                    let sc = self.schema.get(aid);
                    let e = resolve_entity_arg(self, entity, &mut temp_map, &mut fresh_eids, true)?;
                    let db_val = encode_tx_val_to_db(self, val, &mut temp_map, &mut fresh_eids)?;
                    let k16 = val64_to_key16(&self.store.arena, 0, db_val);

                    // Enforce :db/unique
                    if sc.unique != UniqueMode::None {
                        if let Some(entries) = batch_unique.get(&(aid, k16.bytes)) {
                            for &(prev_v, other_e) in entries {
                                if other_e != e
                                    && cmp_val64_exact(&self.store.arena, 0, prev_v, &k16, 0, db_val, &k16) == 0
                                {
                                    return Err(SlateError::UniqueConflict {
                                        attr: attr.clone(),
                                        existing: other_e,
                                    });
                                }
                            }
                        }
                        if let Some(&cached_hit) = unique_disk_cache.get(&(aid, db_val.raw)) {
                            if let Some(other_e) = cached_hit {
                                if other_e != e {
                                    return Err(SlateError::UniqueConflict {
                                        attr: attr.clone(),
                                        existing: other_e,
                                    });
                                }
                            }
                        } else if fresh_eids.contains(&e) {
                            if let Some(other_e) = self.find_first_ave_exact(aid, db_val)? {
                                unique_disk_cache.insert((aid, db_val.raw), Some(other_e));
                                if other_e != e {
                                    return Err(SlateError::UniqueConflict {
                                        attr: attr.clone(),
                                        existing: other_e,
                                    });
                                }
                            } else {
                                unique_disk_cache.insert((aid, db_val.raw), None);
                            }
                        } else {
                            let hits = self.scan_ave_exact(aid, db_val)?;
                            unique_disk_cache.insert((aid, db_val.raw), hits.first().map(|h| h.e));
                            for h in hits {
                                if h.e != e {
                                    return Err(SlateError::UniqueConflict {
                                        attr: attr.clone(),
                                        existing: h.e,
                                    });
                                }
                            }
                        }
                        batch_unique.entry((aid, k16.bytes)).or_default().push((db_val, e));
                    }

                    // Enforce :db/cardinality :one auto-retract of previous different value
                    let mut already_present = false;
                    if sc.cardinality == Cardinality::One {
                        if let Some(&prev_val) = batch_one.get(&(e, aid)) {
                            let pk16 = val64_to_key16(&self.store.arena, 0, prev_val);
                            if cmp_val64_exact(&self.store.arena, 0, prev_val, &pk16, 0, db_val, &k16) == 0 {
                                already_present = true;
                            } else {
                                eav_batch.push(EavEntry { e, a: aid, v: prev_val.raw, op: OP_RETRACT });
                                if !sc.noindex {
                                    ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: prev_val.raw, op: OP_RETRACT });
                                }
                                if sc.is_ref {
                                    if let Some(vr) = self.decode_eid_val(prev_val) {
                                        vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                                    }
                                }
                                retracted += 1;
                            }
                        } else if !fresh_eids.contains(&e) && !self.manifest.eav.is_empty() {
                            let mut existing_vals: [u64; 4] = [0; 4];
                            let mut existing_cnt = 0usize;
                            let mut existing_overflow: Option<Vec<u64>> = None;
                            self.manifest.eav.visit_entity_live(e, Some(aid), &self.storage, &self.cache, |_, _, ov| {
                                if existing_cnt < 4 && existing_overflow.is_none() {
                                    existing_vals[existing_cnt] = ov;
                                    existing_cnt += 1;
                                } else {
                                    let mut vec = existing_overflow.take().unwrap_or_else(|| existing_vals[..existing_cnt].to_vec());
                                    vec.push(ov);
                                    existing_overflow = Some(vec);
                                }
                                true
                            })?;
                            let old_slice: &[u64] = match existing_overflow {
                                Some(ref v) => v.as_slice(),
                                None => &existing_vals[..existing_cnt],
                            };
                            for &old_v in old_slice {
                                let pk16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: old_v });
                                if cmp_val64_exact(&self.store.arena, 0, Val64 { raw: old_v }, &pk16, 0, db_val, &k16) == 0 {
                                    already_present = true;
                                } else {
                                    eav_batch.push(EavEntry { e, a: aid, v: old_v, op: OP_RETRACT });
                                    if !sc.noindex {
                                        ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: old_v, op: OP_RETRACT });
                                    }
                                    if sc.is_ref {
                                        if let Some(vr) = self.decode_eid_val(Val64 { raw: old_v }) {
                                            vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                                        }
                                    }
                                    retracted += 1;
                                }
                            }
                        }
                        batch_one.insert((e, aid), db_val);
                    }

                    if !already_present {
                        self.telemetry.record_ave_write(aid);
                        eav_batch.push(EavEntry { e, a: aid, v: db_val.raw, op: OP_ASSERT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: aid, key16: k16, e, v: db_val.raw, op: OP_ASSERT });
                        }
                        if sc.is_ref {
                            let vr = self.decode_eid_val(db_val)
                                .ok_or_else(|| SlateError::TypeMismatch { attr: attr.clone() })?;
                            vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_ASSERT });
                        }
                        asserted += 1;
                    }
                }
                TxOp::Retract { entity, attr, val } => {
                    let aid = match self.attr_id(attr) {
                        Some(id) => id,
                        None => continue,
                    };
                    let sc = self.schema.get(aid);
                    let e = resolve_entity_arg(self, entity, &mut temp_map, &mut fresh_eids, false)?;
                    let db_val_opt = match val {
                        TxVal::Str(s) if s.len() > BLOB_INLINE_THRESHOLD => {
                            let rh = compute_blob_root_hash(s.as_bytes());
                            self.scan_eav(e, Some(aid))?
                                .into_iter()
                                .map(|ent| Val64 { raw: ent.v })
                                .find(|&v| {
                                    read_blob_ref_from_arena(&self.store.arena, 0, v)
                                        .map_or(false, |br| br.is_str && br.root_hash == rh)
                                })
                        }
                        TxVal::Bin(b) if b.len() > BLOB_INLINE_THRESHOLD => {
                            let rh = compute_blob_root_hash(b);
                            self.scan_eav(e, Some(aid))?
                                .into_iter()
                                .map(|ent| Val64 { raw: ent.v })
                                .find(|&v| {
                                    read_blob_ref_from_arena(&self.store.arena, 0, v)
                                        .map_or(false, |br| !br.is_str && br.root_hash == rh)
                                })
                        }
                        _ => encode_tx_val_no_alloc_blob(self, val, &mut temp_map, &mut fresh_eids)?,
                    };
                    let Some(db_val) = db_val_opt else {
                        continue;
                    };
                    let k16 = val64_to_key16(&self.store.arena, 0, db_val);
                    eav_batch.push(EavEntry { e, a: aid, v: db_val.raw, op: OP_RETRACT });
                    if !sc.noindex {
                        ave_batch.push(AveEntry { a: aid, key16: k16, e, v: db_val.raw, op: OP_RETRACT });
                    }
                    if sc.is_ref {
                        if let Some(vr) = self.decode_eid_val(db_val) {
                            vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                        }
                    }
                    retracted += 1;
                }
                TxOp::RetractAttr { entity, attr } => {
                    let aid = match self.attr_id(attr) {
                        Some(id) => id,
                        None => continue,
                    };
                    let sc = self.schema.get(aid);
                    let e = resolve_entity_arg(self, entity, &mut temp_map, &mut fresh_eids, false)?;
                    let existing = self.scan_eav(e, Some(aid))?;
                    for ent in existing {
                        let k16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
                        eav_batch.push(EavEntry { e, a: aid, v: ent.v, op: OP_RETRACT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: aid, key16: k16, e, v: ent.v, op: OP_RETRACT });
                        }
                        if sc.is_ref {
                            if let Some(vr) = self.decode_eid_val(Val64 { raw: ent.v }) {
                                vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                            }
                        }
                        retracted += 1;
                    }
                }
                TxOp::RetractEntity { entity } | TxOp::RetractSecure { entity } => {
                    if matches!(op, TxOp::RetractSecure { .. }) {
                        need_scrub = true;
                    }
                    let e = resolve_entity_arg(self, entity, &mut temp_map, &mut fresh_eids, false)?;
                    let existing = self.scan_eav(e, None)?;
                    for ent in existing {
                        let sc = self.schema.get(ent.a);
                        let k16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
                        eav_batch.push(EavEntry { e, a: ent.a, v: ent.v, op: OP_RETRACT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: ent.a, key16: k16, e, v: ent.v, op: OP_RETRACT });
                        }
                        if sc.is_ref {
                            if let Some(vr) = self.decode_eid_val(Val64 { raw: ent.v }) {
                                vae_batch.push(VaeEntry { v_ref: vr, a: ent.a, e, op: OP_RETRACT });
                            }
                        }
                        retracted += 1;
                    }
                    // Also retract incoming VAE refs pointing to this entity
                    let incoming = self.scan_vae(e, None)?;
                    for vent in incoming {
                        let sc = self.schema.get(vent.a);
                        let ev_val = self.encode_eid_val(e)?;
                        let k16 = val64_to_key16(&self.store.arena, 0, ev_val);
                        eav_batch.push(EavEntry { e: vent.e, a: vent.a, v: ev_val.raw, op: OP_RETRACT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: vent.a, key16: k16, e: vent.e, v: ev_val.raw, op: OP_RETRACT });
                        }
                        vae_batch.push(VaeEntry { v_ref: e, a: vent.a, e: vent.e, op: OP_RETRACT });
                        retracted += 1;
                    }
                }
            }
        }

        let wal_eav = if need_scrub { Vec::new() } else { eav_batch.clone() };
        self.stage_entries(eav_batch, ave_batch, vae_batch);
        if need_scrub {
            self.live_seq += 1;
            self.compact_scrub()?;
        }

        Ok((
            TxReport {
                tempids: temp_map,
                datoms_asserted: asserted,
                datoms_retracted: retracted,
                commit_seq: self.live_seq,
                scrubbed: need_scrub,
            },
            wal_eav,
        ))
    }

    /// Zero-copy STRATA ingestion: accepts a `KIND_RECORD` or `KIND_VEC`/`KIND_SLICE_VIEW`
    /// of `KIND_RECORD`s from an external `StrataStore`, resolves `:db/unique :identity`
    /// fields and nested `:db.type/ref` records, and commits in a single durable batch.
    pub fn transact_strata(
        &mut self,
        ext_store: &StrataStore,
        root: StrataRef,
    ) -> Result<(Vec<u64>, TxReport), SlateError> {
        let mut eav_batch = Vec::new();
        let mut ave_batch = Vec::new();
        let mut vae_batch = Vec::new();
        let mut batch_unique: HashMap<(u32, [u8; 16]), Vec<(Val64, u64)>> = HashMap::new();
        let mut batch_one: HashMap<(u64, u32), Val64> = HashMap::new();
        let mut entities = Vec::new();
        let mut asserted = 0usize;
        let mut retracted = 0usize;

        match val_tag(root.val) {
            ValTag::EmptyVec => {}
            ValTag::Ref44 => {
                let (_, rel) = decode_ref44(root.val);
                let addr = resolve_rel_addr(root.slot_base, rel, ext_store.arena.len(), false)
                    .ok_or_else(|| SlateError::InvalidQuery("bad root ref".into()))?;
                let kind = header_kind(ext_store.arena.read_word(addr));
                if kind == KIND_RECORD {
                    let e = self.ingest_strata_record(
                        ext_store,
                        root,
                        &mut eav_batch,
                        &mut ave_batch,
                        &mut vae_batch,
                        &mut batch_unique,
                        &mut batch_one,
                        &mut asserted,
                        &mut retracted,
                    )?;
                    entities.push(e);
                } else if kind == KIND_VEC || kind == KIND_SLICE_VIEW {
                    let n = ext_store
                        .vec_len(root)
                        .ok_or_else(|| SlateError::InvalidQuery("bad vec".into()))?;
                    for i in 0..n {
                        let elem = ext_store
                            .vec_get(root, i)
                            .ok_or_else(|| SlateError::InvalidQuery("bad vec elem".into()))?;
                        let e = self.ingest_strata_record(
                            ext_store,
                            elem,
                            &mut eav_batch,
                            &mut ave_batch,
                            &mut vae_batch,
                            &mut batch_unique,
                            &mut batch_one,
                            &mut asserted,
                            &mut retracted,
                        )?;
                        entities.push(e);
                    }
                } else {
                    return Err(SlateError::InvalidQuery("expected STRATA Record or Vec<Record>".into()));
                }
            }
            _ => {
                return Err(SlateError::InvalidQuery("expected STRATA Record or Vec<Record>".into()));
            }
        }

        let wal_eav = eav_batch.clone();
        self.stage_entries(eav_batch, ave_batch, vae_batch);
        self.commit_wal_or_checkpoint(&wal_eav)?;
        Ok((
            entities,
            TxReport {
                tempids: HashMap::new(),
                datoms_asserted: asserted,
                datoms_retracted: retracted,
                commit_seq: self.live_seq,
                scrubbed: false,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn ingest_strata_record(
        &mut self,
        ext_store: &StrataStore,
        rec_ref: StrataRef,
        eav_batch: &mut Vec<EavEntry>,
        ave_batch: &mut Vec<AveEntry>,
        vae_batch: &mut Vec<VaeEntry>,
        batch_unique: &mut HashMap<(u32, [u8; 16]), Vec<(Val64, u64)>>,
        batch_one: &mut HashMap<(u64, u32), Val64>,
        asserted: &mut usize,
        retracted: &mut usize,
    ) -> Result<u64, SlateError> {
        let fields = extract_strata_record_fields(ext_store, rec_ref)
            .ok_or_else(|| SlateError::InvalidQuery("invalid STRATA KIND_RECORD".into()))?;

        // Check for explicit `:db/id` or `:db/unique :identity` upsert (including intra-batch!)
        let mut eid_opt: Option<u64> = None;
        for (name, slot_base, val) in &fields {
            if name == ":db/id" {
                if let Some(id) = ext_store.read_i64(StrataRef { slot_base: *slot_base, val: *val }) {
                    if id > 0 {
                        eid_opt = Some(id as u64);
                    }
                }
            }
        }
        if eid_opt.is_none() {
            for (name, slot_base, val) in &fields {
                if name == ":db/id" {
                    continue;
                }
                if let Some(aid) = self.attr_id(name) {
                    let sc = self.schema.get(aid);
                    if sc.unique == UniqueMode::Identity {
                        let db_val = import_val_to_db(
                            ext_store,
                            StrataRef { slot_base: *slot_base, val: *val },
                            &mut self.store,
                        )
                        .ok_or(SlateError::ArenaFull)?;
                        let k16 = val64_to_key16(&self.store.arena, 0, db_val);
                        if let Some(entries) = batch_unique.get(&(aid, k16.bytes)) {
                            for &(pv, pe) in entries {
                                if cmp_val64_exact(&self.store.arena, 0, pv, &k16, 0, db_val, &k16) == 0 {
                                    eid_opt = Some(pe);
                                    break;
                                }
                            }
                        }
                        if eid_opt.is_some() {
                            break;
                        }
                        let hits = self.scan_ave_exact(aid, db_val)?;
                        if let Some(h) = hits.first() {
                            eid_opt = Some(h.e);
                            break;
                        }
                    }
                }
            }
        }
        let e = eid_opt.unwrap_or_else(|| self.alloc_eid());

        for (name, slot_base, val) in fields {
            if name == ":db/id" {
                continue;
            }
            let aid = ensure_attr_id(&mut self.store, &name)?;
            let sc = self.schema.get(aid);

            // Handle nested KIND_RECORD when schema specifies ValueType::Ref
            let sref = StrataRef { slot_base, val };
            let db_val = if val_tag(val) == ValTag::Ref44 {
                let (vk, rel) = decode_ref44(val);
                let addr = resolve_rel_addr(slot_base, rel, ext_store.arena.len(), false)
                    .ok_or(SlateError::ArenaFull)?;
                let hdr = ext_store.arena.read_word(addr);
                let hk = header_kind(hdr);
                if sc.is_ref && hk == KIND_RECORD {
                    let child_e = self.ingest_strata_record(
                        ext_store,
                        sref,
                        eav_batch,
                        ave_batch,
                        vae_batch,
                        batch_unique,
                        batch_one,
                        asserted,
                        retracted,
                    )?;
                    self.encode_eid_val(child_e)?
                } else if (vk == KIND_STR || vk == KIND_BIN)
                    && (header_len(hdr) as usize) > BLOB_INLINE_THRESHOLD
                {
                    let blen = header_len(hdr) as usize;
                    let bytes = read_bytes_from_arena(&ext_store.arena, addr + 1, blen);
                    if vk == KIND_STR {
                        self.encode_str_bytes_tiering(&bytes)?
                    } else {
                        self.encode_bin_bytes_tiering(&bytes)?
                    }
                } else {
                    import_val_to_db(ext_store, sref, &mut self.store).ok_or(SlateError::ArenaFull)?
                }
            } else {
                import_val_to_db(ext_store, sref, &mut self.store).ok_or(SlateError::ArenaFull)?
            };

            let k16 = val64_to_key16(&self.store.arena, 0, db_val);

            if sc.unique != UniqueMode::None {
                if let Some(entries) = batch_unique.get(&(aid, k16.bytes)) {
                    for &(pv, other_e) in entries {
                        if other_e != e
                            && cmp_val64_exact(&self.store.arena, 0, pv, &k16, 0, db_val, &k16) == 0
                        {
                            return Err(SlateError::UniqueConflict { attr: name, existing: other_e });
                        }
                    }
                }
                let hits = self.scan_ave_exact(aid, db_val)?;
                for h in hits {
                    if h.e != e {
                        return Err(SlateError::UniqueConflict { attr: name, existing: h.e });
                    }
                }
                batch_unique.entry((aid, k16.bytes)).or_default().push((db_val, e));
            }

            let mut already_present = false;
            if sc.cardinality == Cardinality::One {
                if let Some(&prev_val) = batch_one.get(&(e, aid)) {
                    let pk16 = val64_to_key16(&self.store.arena, 0, prev_val);
                    if cmp_val64_exact(&self.store.arena, 0, prev_val, &pk16, 0, db_val, &k16) == 0 {
                        already_present = true;
                    } else {
                        eav_batch.push(EavEntry { e, a: aid, v: prev_val.raw, op: OP_RETRACT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: prev_val.raw, op: OP_RETRACT });
                        }
                        if sc.is_ref {
                            if let Some(vr) = self.decode_eid_val(prev_val) {
                                vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                            }
                        }
                        *retracted += 1;
                    }
                } else {
                    let existing = self.scan_eav(e, Some(aid))?;
                    for old in existing {
                        let pk16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: old.v });
                        if cmp_val64_exact(&self.store.arena, 0, Val64 { raw: old.v }, &pk16, 0, db_val, &k16) == 0 {
                            already_present = true;
                        } else {
                            eav_batch.push(EavEntry { e, a: aid, v: old.v, op: OP_RETRACT });
                            if !sc.noindex {
                                ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: old.v, op: OP_RETRACT });
                            }
                            if sc.is_ref {
                                if let Some(vr) = self.decode_eid_val(Val64 { raw: old.v }) {
                                    vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                                }
                            }
                            *retracted += 1;
                        }
                    }
                }
                batch_one.insert((e, aid), db_val);
            }

            if !already_present {
                self.telemetry.record_ave_write(aid);
                eav_batch.push(EavEntry { e, a: aid, v: db_val.raw, op: OP_ASSERT });
                if !sc.noindex {
                    ave_batch.push(AveEntry { a: aid, key16: k16, e, v: db_val.raw, op: OP_ASSERT });
                }
                if sc.is_ref {
                    let vr = self.decode_eid_val(db_val)
                        .ok_or_else(|| SlateError::TypeMismatch { attr: name })?;
                    vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_ASSERT });
                }
                *asserted += 1;
            }
        }
        Ok(e)
    }
}

/// Pre-resolved attribute handle for zero-lookup `TypedTxBatch` ingestion.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct AttrHandle(pub u32);

#[derive(Copy, Clone, Debug)]
enum TypedValRef {
    Nil,
    Bool(bool),
    I64(i64),
    U64(u64),
    F64(f64),
    Ref(u64),
    StrSlice { off: u32, len: u32 },
    BinSlice { off: u32, len: u32 },
}

#[derive(Copy, Clone, Debug)]
struct TypedAssert {
    eid: u64,
    attr: AttrHandle,
    val: TypedValRef,
    is_fresh: bool,
}

/// Zero-boxing columnar batch builder for high-throughput typed OLTP/time-series ingestion.
/// All strings/blobs pack into one contiguous `str_buf` with zero per-datom heap allocations.
#[derive(Clone, Default, Debug)]
pub struct TypedTxBatch {
    ops: Vec<TypedAssert>,
    str_buf: Vec<u8>,
    pub all_fresh: bool,
}

impl TypedTxBatch {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(ops_cap: usize, str_cap: usize) -> Self {
        Self {
            ops: Vec::with_capacity(ops_cap),
            str_buf: Vec::with_capacity(str_cap),
            all_fresh: false,
        }
    }

    pub fn new_fresh(ops_cap: usize, str_cap: usize) -> Self {
        Self {
            ops: Vec::with_capacity(ops_cap),
            str_buf: Vec::with_capacity(str_cap),
            all_fresh: true,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.ops.clear();
        self.str_buf.clear();
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.ops.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    #[inline]
    pub fn set_all_fresh(&mut self, all_fresh: bool) {
        self.all_fresh = all_fresh;
    }

    #[inline]
    pub fn assert_nil(&mut self, eid: u64, attr: AttrHandle) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::Nil, is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_bool(&mut self, eid: u64, attr: AttrHandle, v: bool) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::Bool(v), is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_i64(&mut self, eid: u64, attr: AttrHandle, v: i64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::I64(v), is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_u64(&mut self, eid: u64, attr: AttrHandle, v: u64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::U64(v), is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_f64(&mut self, eid: u64, attr: AttrHandle, v: f64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::F64(v), is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_ref(&mut self, eid: u64, attr: AttrHandle, target_eid: u64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::Ref(target_eid), is_fresh: self.all_fresh });
    }

    #[inline]
    pub fn assert_str(&mut self, eid: u64, attr: AttrHandle, s: &str) {
        let off = self.str_buf.len() as u32;
        let len = s.len() as u32;
        self.str_buf.extend_from_slice(s.as_bytes());
        self.ops.push(TypedAssert {
            eid,
            attr,
            val: TypedValRef::StrSlice { off, len },
            is_fresh: self.all_fresh,
        });
    }

    #[inline]
    pub fn assert_bin(&mut self, eid: u64, attr: AttrHandle, b: &[u8]) {
        let off = self.str_buf.len() as u32;
        let len = b.len() as u32;
        self.str_buf.extend_from_slice(b);
        self.ops.push(TypedAssert {
            eid,
            attr,
            val: TypedValRef::BinSlice { off, len },
            is_fresh: self.all_fresh,
        });
    }

    #[inline]
    pub fn assert_fresh_i64(&mut self, eid: u64, attr: AttrHandle, v: i64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::I64(v), is_fresh: true });
    }

    #[inline]
    pub fn assert_fresh_f64(&mut self, eid: u64, attr: AttrHandle, v: f64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::F64(v), is_fresh: true });
    }

    #[inline]
    pub fn assert_fresh_str(&mut self, eid: u64, attr: AttrHandle, s: &str) {
        let off = self.str_buf.len() as u32;
        let len = s.len() as u32;
        self.str_buf.extend_from_slice(s.as_bytes());
        self.ops.push(TypedAssert {
            eid,
            attr,
            val: TypedValRef::StrSlice { off, len },
            is_fresh: true,
        });
    }

    #[inline]
    pub fn assert_fresh_ref(&mut self, eid: u64, attr: AttrHandle, target_eid: u64) {
        self.ops.push(TypedAssert { eid, attr, val: TypedValRef::Ref(target_eid), is_fresh: true });
    }
}

impl<S: Storage> SlateDb<S> {
    /// Intern / resolve an attribute name once for zero-lookup `TypedTxBatch` ingestion.
    pub fn attr_handle(&mut self, name: &str) -> Result<AttrHandle, SlateError> {
        let aid = ensure_attr_id(&mut self.store, name)?;
        Ok(AttrHandle(aid))
    }

    pub fn transact_typed(&mut self, batch: &TypedTxBatch) -> Result<TxReport, SlateError> {
        let (report, eav_batch) = self.transact_typed_staged(batch)?;
        self.commit_wal_or_checkpoint(&eav_batch)?;
        Ok(TxReport {
            commit_seq: self.live_seq,
            ..report
        })
    }

    pub fn transact_typed_buffered(&mut self, batch: &TypedTxBatch) -> Result<TxReport, SlateError> {
        let (report, _) = self.transact_typed_staged(batch)?;
        Ok(report)
    }

    pub(crate) fn transact_typed_staged(
        &mut self,
        batch: &TypedTxBatch,
    ) -> Result<(TxReport, Vec<EavEntry>), SlateError> {
        let saved_next_eid = self.superblock.next_eid;
        let saved_arena_len = self.store.arena.words.len();
        let saved_sym_len = self.store.syms.symbols.len();
        let saved_pending_blobs_len = self.pending_wal_blobs.len();
        let res = self.transact_typed_staged_inner(batch);
        if res.is_err() {
            rollback_staged_allocs(
                self,
                saved_next_eid,
                saved_arena_len,
                saved_sym_len,
                saved_pending_blobs_len,
            );
        }
        res
    }

    fn transact_typed_staged_inner(
        &mut self,
        batch: &TypedTxBatch,
    ) -> Result<(TxReport, Vec<EavEntry>), SlateError> {
        let n = batch.ops.len();
        let mut eav_batch: Vec<EavEntry> = Vec::with_capacity(n);
        let mut ave_batch: Vec<AveEntry> = Vec::with_capacity(n);
        let mut vae_batch: Vec<VaeEntry> = Vec::new();
        let mut asserted = 0usize;
        let mut retracted = 0usize;
        let mut batch_unique: HashMap<(u32, [u8; 16]), Vec<(Val64, u64)>> = HashMap::new();
        let mut batch_one: HashMap<(u64, u32), Val64> = HashMap::with_capacity(n);

        for &op in &batch.ops {
            let aid = op.attr.0;
            let e = op.eid;
            let sc = self.schema.get(aid);
            let db_val = match op.val {
                TypedValRef::Nil => strata::val64::val_nil(),
                TypedValRef::Bool(b) => strata::val64::val_bool(b),
                TypedValRef::I64(i) => encode_i64_to_db(&mut self.store, i)?,
                TypedValRef::U64(u) => encode_u64_to_db(&mut self.store, u)?,
                TypedValRef::F64(f) => strata::val64::canonicalize_f64_bits(f.to_bits()),
                TypedValRef::Ref(target) => self.encode_eid_val(target)?,
                TypedValRef::StrSlice { off, len } => {
                    let s = &batch.str_buf[off as usize..(off as usize + len as usize)];
                    self.encode_str_bytes_tiering(s)?
                }
                TypedValRef::BinSlice { off, len } => {
                    let b = &batch.str_buf[off as usize..(off as usize + len as usize)];
                    self.encode_bin_bytes_tiering(b)?
                }
            };
            let k16 = val64_to_key16(&self.store.arena, 0, db_val);

            if sc.unique != UniqueMode::None {
                let attr_name = self
                    .store
                    .syms
                    .symbols
                    .get(aid as usize)
                    .and_then(|b| std::str::from_utf8(b).ok())
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("attr#{}", aid));
                if let Some(entries) = batch_unique.get(&(aid, k16.bytes)) {
                    for &(prev_v, other_e) in entries {
                        if other_e != e
                            && cmp_val64_exact(&self.store.arena, 0, prev_v, &k16, 0, db_val, &k16) == 0
                        {
                            return Err(SlateError::UniqueConflict {
                                attr: attr_name,
                                existing: other_e,
                            });
                        }
                    }
                }
                if !self.manifest.ave.is_empty() {
                    if let Some(other_e) = self.find_first_ave_exact(aid, db_val)? {
                        if other_e != e {
                            return Err(SlateError::UniqueConflict {
                                attr: attr_name,
                                existing: other_e,
                            });
                        }
                    }
                }
                batch_unique.entry((aid, k16.bytes)).or_default().push((db_val, e));
            }

            let mut already_present = false;
            if sc.cardinality == Cardinality::One {
                if let Some(&prev_val) = batch_one.get(&(e, aid)) {
                    let pk16 = val64_to_key16(&self.store.arena, 0, prev_val);
                    if cmp_val64_exact(&self.store.arena, 0, prev_val, &pk16, 0, db_val, &k16) == 0 {
                        already_present = true;
                    } else {
                        eav_batch.push(EavEntry { e, a: aid, v: prev_val.raw, op: OP_RETRACT });
                        if !sc.noindex {
                            ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: prev_val.raw, op: OP_RETRACT });
                        }
                        if sc.is_ref {
                            if let Some(vr) = self.decode_eid_val(prev_val) {
                                vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                            }
                        }
                        retracted += 1;
                    }
                } else if !op.is_fresh && !self.manifest.eav.is_empty() {
                    let mut existing_vals: [u64; 4] = [0; 4];
                    let mut existing_cnt = 0usize;
                    let mut existing_overflow: Option<Vec<u64>> = None;
                    self.manifest.eav.visit_entity_live(e, Some(aid), &self.storage, &self.cache, |_, _, ov| {
                        if existing_cnt < 4 && existing_overflow.is_none() {
                            existing_vals[existing_cnt] = ov;
                            existing_cnt += 1;
                        } else {
                            let mut vec = existing_overflow.take().unwrap_or_else(|| existing_vals[..existing_cnt].to_vec());
                            vec.push(ov);
                            existing_overflow = Some(vec);
                        }
                        true
                    })?;
                    let old_slice: &[u64] = match existing_overflow {
                        Some(ref v) => v.as_slice(),
                        None => &existing_vals[..existing_cnt],
                    };
                    for &old_v in old_slice {
                        let pk16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: old_v });
                        if cmp_val64_exact(&self.store.arena, 0, Val64 { raw: old_v }, &pk16, 0, db_val, &k16) == 0 {
                            already_present = true;
                        } else {
                            eav_batch.push(EavEntry { e, a: aid, v: old_v, op: OP_RETRACT });
                            if !sc.noindex {
                                ave_batch.push(AveEntry { a: aid, key16: pk16, e, v: old_v, op: OP_RETRACT });
                            }
                            if sc.is_ref {
                                if let Some(vr) = self.decode_eid_val(Val64 { raw: old_v }) {
                                    vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_RETRACT });
                                }
                            }
                            retracted += 1;
                        }
                    }
                }
                batch_one.insert((e, aid), db_val);
            }

            if !already_present {
                self.telemetry.record_ave_write(aid);
                eav_batch.push(EavEntry { e, a: aid, v: db_val.raw, op: OP_ASSERT });
                if !sc.noindex {
                    ave_batch.push(AveEntry { a: aid, key16: k16, e, v: db_val.raw, op: OP_ASSERT });
                }
                if sc.is_ref {
                    let vr = self.decode_eid_val(db_val).ok_or_else(|| SlateError::TypeMismatch {
                        attr: self
                            .store
                            .syms
                            .symbols
                            .get(aid as usize)
                            .and_then(|b| std::str::from_utf8(b).ok())
                            .map(str::to_string)
                            .unwrap_or_else(|| format!("attr#{}", aid)),
                    })?;
                    vae_batch.push(VaeEntry { v_ref: vr, a: aid, e, op: OP_ASSERT });
                }
                asserted += 1;
            }
        }

        let wal_eav = eav_batch.clone();
        self.stage_entries(eav_batch, ave_batch, vae_batch);
        Ok((
            TxReport {
                tempids: HashMap::new(),
                datoms_asserted: asserted,
                datoms_retracted: retracted,
                commit_seq: self.live_seq,
                scrubbed: false,
            },
            wal_eav,
        ))
    }
}

/// Normalize a `KIND_I64` or `KIND_U64` internal allocation helper (unused externally).
#[allow(dead_code)]
pub(crate) fn _normalize_int_ref(store: &mut StrataStore, r: StrataRef) -> Option<Val64> {
    if val_tag(r.val) == ValTag::Ref44 {
        let (kind, rel) = decode_ref44(r.val);
        let target = resolve_rel_addr(r.slot_base, rel, store.arena.len(), false)?;
        let _ = (KIND_I64, KIND_U64);
        make_rel_ref(kind, 0, target)
    } else {
        Some(r.val)
    }
}
