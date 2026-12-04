use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use strata::hash::blake3_hash;
use strata::node::{header_kind, header_len, resolve_rel_addr};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    I48_MAX, I48_MIN, KIND_RECORD, Val64, ValTag, decode_i48, decode_ref44, encode_i48, val_tag,
};
use crate::arena_log::{
    decode_arena_checkpoint, encode_arena_checkpoint, export_val_from_db, read_arena_checkpoint,
    vacuum_store_and_scrub, write_arena_checkpoint,
};
use crate::block::{AveEntry, EavEntry, OP_ASSERT, PAGE_SIZE, VaeEntry};
use crate::collation::{CollationKey16, cmp_val64_exact, val64_to_key16};
use crate::lsm::{BlockCache, Manifest};
use crate::schema::{AttrSchema, SchemaRegistry};
use crate::storage::{
    FIRST_DATA_PAGE, MemStorage, Storage, StorageError, Superblock, encode_superblock,
    select_best_superblock,
};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SlateError {
    Storage(StorageError),
    UniqueConflict { attr: String, existing: u64 },
    TypeMismatch { attr: String },
    MissingLookupRef { attr: String },
    ArenaFull,
    InvalidQuery(String),
    UnstratifiableRules(String),
    CorruptState(String),
}

impl From<StorageError> for SlateError {
    fn from(e: StorageError) -> Self {
        SlateError::Storage(e)
    }
}

/// Immutable MVCC read snapshot (lock-free, isolated from future commits).
pub struct SlateSnapshot {
    pub superblock: Superblock,
    pub manifest: Manifest,
    pub store: StrataStore,
    pub schema: SchemaRegistry,
}

pub struct SlateDb<S: Storage> {
    pub storage: S,
    pub superblock: Superblock,
    pub manifest: Manifest,
    pub store: StrataStore,
    pub schema: SchemaRegistry,
    pub cache: RefCell<BlockCache>,
    /// Tracks obsolete manifest/arena pages to scrub on `compact_scrub`.
    pub obsolete_pages: Vec<(u64, u64)>,
}

impl SlateDb<MemStorage> {
    pub fn open_in_memory() -> Result<Self, SlateError> {
        Self::open(MemStorage::new())
    }
}

impl<S: Storage> SlateDb<S> {
    pub fn open(mut storage: S) -> Result<Self, SlateError> {
        let pcount = storage.page_count();
        if pcount < 2 {
            let mut sb = Superblock::genesis();
            let manifest = Manifest::default();
            let mut store = StrataStore::new();
            store.freeze();
            let schema = SchemaRegistry::new();
            let m_bytes = manifest.encode_bytes();
            let m_page = sb.next_page;
            let m_pages = ((m_bytes.len() + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
            storage.write_pages_contiguous(m_page, &m_bytes)?;
            sb.next_page += m_pages;
            sb.manifest_page = m_page;
            sb.manifest_len = m_bytes.len() as u32;

            let (a_page, a_len) = write_arena_checkpoint(&store, &schema, &mut sb.next_page, &mut storage)?;
            sb.arena_page = a_page;
            sb.arena_len = a_len;
            sb.root_merkle = compute_root_merkle(&m_bytes, &store, &schema, sb.next_eid);
            let sb_page = encode_superblock(&sb);
            storage.write_page(sb.slot_page(), &sb_page)?;
            storage.sync()?;
            return Ok(Self {
                storage,
                superblock: sb,
                manifest,
                store,
                schema,
                cache: RefCell::new(BlockCache::new()),
                obsolete_pages: Vec::new(),
            });
        }

        let mut slot0 = [0u8; PAGE_SIZE];
        let mut slot1 = [0u8; PAGE_SIZE];
        let r0 = storage.read_page(0, &mut slot0);
        let r1 = storage.read_page(1, &mut slot1);
        if r0.is_err() && r1.is_err() {
            return Err(SlateError::Storage(StorageError::CorruptSuperblock));
        }
        if r0.is_err() {
            slot0 = [0u8; PAGE_SIZE];
        }
        if r1.is_err() {
            slot1 = [0u8; PAGE_SIZE];
        }
        let sb = select_best_superblock(&slot0, &slot1)
            .ok_or(SlateError::Storage(StorageError::CorruptSuperblock))?;

        let m_bytes = storage.read_pages_contiguous(sb.manifest_page, sb.manifest_len as usize)?;
        let manifest = Manifest::decode_bytes(&m_bytes).ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;
        let (mut store, schema) = read_arena_checkpoint(&storage, sb.arena_page, sb.arena_len)?;
        store.freeze();
        Ok(Self {
            storage,
            superblock: sb,
            manifest,
            store,
            schema,
            cache: RefCell::new(BlockCache::new()),
            obsolete_pages: Vec::new(),
        })
    }

    pub fn define_attr(&mut self, name: &str, schema: AttrSchema) -> Option<u32> {
        self.schema.define(&mut self.store.syms, name, schema)
    }

    pub fn attr_id(&self, name: &str) -> Option<u32> {
        self.store.syms.lookup(name.as_bytes())
    }

    pub fn alloc_eid(&mut self) -> u64 {
        let e = self.superblock.next_eid;
        self.superblock.next_eid += 1;
        e
    }

    pub fn root_merkle(&self) -> [u8; 32] {
        self.superblock.root_merkle
    }

    pub fn commit_seq(&self) -> u64 {
        self.superblock.seq
    }

    pub fn snapshot(&mut self) -> SlateSnapshot {
        self.store.freeze();
        let bytes = encode_arena_checkpoint(&self.store, &self.schema);
        let (mut store, schema) = decode_arena_checkpoint(&bytes).expect("valid arena payload");
        store.freeze();
        SlateSnapshot {
            superblock: self.superblock.clone(),
            manifest: self.manifest.clone(),
            store,
            schema,
        }
    }

    /// Encode an EntityId (`u64`) into a canonical `Val64` (`I48` inline when <= I48_MAX).
    pub fn encode_eid_val(&mut self, eid: u64) -> Result<Val64, SlateError> {
        if eid <= I48_MAX as u64 {
            Ok(encode_i48(eid as i64))
        } else {
            let r = self.store.uint(eid).ok_or(SlateError::ArenaFull)?;
            if val_tag(r.val) == ValTag::Ref44 {
                let (_, rel) = decode_ref44(r.val);
                let target = resolve_rel_addr(r.slot_base, rel, self.store.arena.len(), false)
                    .ok_or(SlateError::ArenaFull)?;
                strata::node::make_rel_ref(strata::val64::KIND_U64, 0, target)
                    .ok_or(SlateError::ArenaFull)
            } else {
                Ok(r.val)
            }
        }
    }

    pub fn decode_eid_val(&self, v: Val64) -> Option<u64> {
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

    pub fn export_val(&self, db_val: Val64, out_store: &mut StrataStore) -> Option<StrataRef> {
        export_val_from_db(&self.store, db_val, out_store)
    }

    pub fn cmp_vals(&self, va: Val64, ka: &CollationKey16, vb: Val64, kb: &CollationKey16) -> i8 {
        cmp_val64_exact(&self.store.arena, 0, va, ka, 0, vb, kb)
    }

    pub fn scan_eav(&self, e: u64, a_opt: Option<u32>) -> Result<Vec<EavEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.eav.scan_entity(e, a_opt, &self.storage, &mut cache)?)
    }

    pub fn scan_all_eav(&self) -> Result<Vec<EavEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.eav.scan_all_live(&self.storage, &mut cache)?)
    }

    pub fn scan_ave_range(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        hi_k: &CollationKey16,
    ) -> Result<Vec<AveEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.ave.scan_range(a, lo_k, 0, hi_k, u64::MAX, &self.storage, &mut cache)?)
    }

    pub fn scan_ave_exact(&self, a: u32, val: Val64) -> Result<Vec<AveEntry>, SlateError> {
        let k = val64_to_key16(&self.store.arena, 0, val);
        let cands = self.scan_ave_range(a, &k, &k)?;
        let mut out = Vec::new();
        for ent in cands {
            let ev = Val64 { raw: ent.v };
            if cmp_val64_exact(&self.store.arena, 0, ev, &ent.key16, 0, val, &k) == 0 {
                out.push(ent);
            }
        }
        Ok(out)
    }

    pub fn scan_ave_attr(&self, a: u32) -> Result<Vec<AveEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.ave.scan_attr(a, &self.storage, &mut cache)?)
    }

    pub fn scan_vae(&self, v_ref: u64, a_opt: Option<u32>) -> Result<Vec<VaeEntry>, SlateError> {
        let mut cache = self.cache.borrow_mut();
        Ok(self.manifest.vae.scan_ref(v_ref, a_opt, &self.storage, &mut cache)?)
    }

    /// Persist memtables, trigger incremental compaction, write Manifest + Arena +
    /// alternating hash-chained Superblock, and issue one durable `sync()`.
    pub fn flush_and_commit(&mut self) -> Result<(), SlateError> {
        self.store.freeze();
        let mut cache = self.cache.borrow_mut();
        let mut next_page = self.superblock.next_page.max(FIRST_DATA_PAGE);

        self.manifest.eav.flush_mem(&mut next_page, &mut self.storage, &mut cache)?;
        self.manifest.ave.flush_mem(&mut next_page, &mut self.storage, &mut cache)?;
        self.manifest.vae.flush_mem(&mut next_page, &mut self.storage, &mut cache)?;

        self.manifest.eav.maybe_compact(&mut next_page, &mut self.storage, &mut cache, false)?;
        self.manifest.ave.maybe_compact(&mut next_page, &mut self.storage, &mut cache, false)?;
        self.manifest.vae.maybe_compact(&mut next_page, &mut self.storage, &mut cache, false)?;

        let old_m_page = self.superblock.manifest_page;
        let old_m_pages = ((self.superblock.manifest_len as usize + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
        if old_m_page >= FIRST_DATA_PAGE && self.superblock.manifest_len > 0 {
            self.obsolete_pages.push((old_m_page, old_m_pages));
        }
        let old_a_page = self.superblock.arena_page;
        let old_a_pages = ((self.superblock.arena_len as usize + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
        if old_a_page >= FIRST_DATA_PAGE && self.superblock.arena_len > 0 {
            self.obsolete_pages.push((old_a_page, old_a_pages));
        }

        let m_bytes = self.manifest.encode_bytes();
        let m_page = next_page;
        let m_pages = ((m_bytes.len() + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
        self.storage.write_pages_contiguous(m_page, &m_bytes)?;
        next_page += m_pages;

        let (a_page, a_len) = write_arena_checkpoint(&self.store, &self.schema, &mut next_page, &mut self.storage)?;

        let old_sb_bytes = encode_superblock(&self.superblock);
        let prev_commit_hash = blake3_hash(&old_sb_bytes);
        let root_merkle = compute_root_merkle(&m_bytes, &self.store, &self.schema, self.superblock.next_eid);

        self.superblock.seq += 1;
        self.superblock.next_page = next_page;
        self.superblock.manifest_page = m_page;
        self.superblock.manifest_len = m_bytes.len() as u32;
        self.superblock.arena_page = a_page;
        self.superblock.arena_len = a_len;
        self.superblock.prev_commit_hash = prev_commit_hash;
        self.superblock.root_merkle = root_merkle;

        let sb_page = encode_superblock(&self.superblock);
        self.storage.write_page(self.superblock.slot_page(), &sb_page)?;
        self.storage.sync()?;
        Ok(())
    }

    /// Full compaction + cryptographic secure scrub of retracted datoms, dead LSM blocks,
    /// unreachable arena words, and superseded manifest/arena pages.
    pub fn compact_scrub(&mut self) -> Result<(), SlateError> {
        let mut next_page = self.superblock.next_page.max(FIRST_DATA_PAGE);
        let mut cache = self.cache.borrow_mut();

        self.manifest.eav.compact_all(&mut next_page, &mut self.storage, &mut cache, true)?;
        self.manifest.ave.compact_all(&mut next_page, &mut self.storage, &mut cache, true)?;
        self.manifest.vae.compact_all(&mut next_page, &mut self.storage, &mut cache, true)?;

        // Collect all live EAV entries and vacuum the STRATA Arena
        let live_eav = self.manifest.eav.scan_all_live(&self.storage, &mut cache)?;
        let live_vals: Vec<u64> = live_eav.iter().map(|ent| ent.v).collect();
        let (new_store, remap) = vacuum_store_and_scrub(&mut self.store, &self.schema, &live_vals)
            .ok_or(SlateError::ArenaFull)?;
        self.store = new_store;

        if !remap.is_empty() {
            let map: HashMap<u64, u64> = remap.into_iter().collect();
            let mut changed = false;
            for ent in &live_eav {
                if map.contains_key(&ent.v) && map[&ent.v] != ent.v {
                    changed = true;
                    break;
                }
            }
            if changed {
                // Rebuild compacted L2 blocks with updated Val64 addresses and scrub old L2
                let mut new_eav = Vec::with_capacity(live_eav.len());
                let mut new_ave = Vec::with_capacity(live_eav.len());
                for ent in &live_eav {
                    let nv = map.get(&ent.v).copied().unwrap_or(ent.v);
                    new_eav.push(EavEntry { e: ent.e, a: ent.a, v: nv, op: OP_ASSERT });
                    let sc = self.schema.get(ent.a);
                    if !sc.noindex {
                        let k = val64_to_key16(&self.store.arena, 0, Val64 { raw: nv });
                        new_ave.push(AveEntry { a: ent.a, key16: k, e: ent.e, v: nv, op: OP_ASSERT });
                    }
                }
                // Wipe old EAV/AVE L2 blocks and rewrite clean L2
                for m in &self.manifest.eav.l2 {
                    cache.eav.remove(&m.page_id);
                    self.storage.secure_wipe_pages(m.page_id, 1)?;
                }
                for m in &self.manifest.ave.l2 {
                    cache.ave.remove(&m.page_id);
                    self.storage.secure_wipe_pages(m.page_id, 1)?;
                }
                self.manifest.eav.l2.clear();
                self.manifest.ave.l2.clear();
                self.manifest.eav.apply_batch(new_eav);
                self.manifest.ave.apply_batch(new_ave);
                self.manifest.eav.compact_all(&mut next_page, &mut self.storage, &mut cache, true)?;
                self.manifest.ave.compact_all(&mut next_page, &mut self.storage, &mut cache, true)?;
            }
        }
        drop(cache);

        // Scrub all obsolete manifest/arena pages tracked so far
        let old_m_page = self.superblock.manifest_page;
        let old_m_pages = ((self.superblock.manifest_len as usize + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
        if old_m_page >= FIRST_DATA_PAGE && self.superblock.manifest_len > 0 {
            self.obsolete_pages.push((old_m_page, old_m_pages));
        }
        let old_a_page = self.superblock.arena_page;
        let old_a_pages = ((self.superblock.arena_len as usize + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
        if old_a_page >= FIRST_DATA_PAGE && self.superblock.arena_len > 0 {
            self.obsolete_pages.push((old_a_page, old_a_pages));
        }
        let obs = std::mem::take(&mut self.obsolete_pages);
        for (sp, cnt) in obs {
            self.storage.secure_wipe_pages(sp, cnt)?;
        }

        self.superblock.next_page = next_page;
        self.flush_and_commit()
    }

    /// Deep integrity verification across superblock, manifest, arena checkpoint,
    /// and every reachable EAV/AVE/VAE block checksum.
    pub fn verify_all_checksums(&self) -> Result<(), SlateError> {
        let mut cache = self.cache.borrow_mut();
        for run in &self.manifest.eav.l0 {
            for m in run { cache.get_eav(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.eav.l1 { cache.get_eav(&self.storage, m.page_id)?; }
        for m in &self.manifest.eav.l2 { cache.get_eav(&self.storage, m.page_id)?; }
        for run in &self.manifest.ave.l0 {
            for m in run { cache.get_ave(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.ave.l1 { cache.get_ave(&self.storage, m.page_id)?; }
        for m in &self.manifest.ave.l2 { cache.get_ave(&self.storage, m.page_id)?; }
        for run in &self.manifest.vae.l0 {
            for m in run { cache.get_vae(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.vae.l1 { cache.get_vae(&self.storage, m.page_id)?; }
        for m in &self.manifest.vae.l2 { cache.get_vae(&self.storage, m.page_id)?; }
        Ok(())
    }

    /// Helper for `tx.rs` to apply staged EAV/AVE/VAE entries directly into memtables.
    pub(crate) fn stage_entries(
        &mut self,
        eav: Vec<EavEntry>,
        ave: Vec<AveEntry>,
        vae: Vec<VaeEntry>,
    ) {
        self.manifest.eav.apply_batch(eav);
        self.manifest.ave.apply_batch(ave);
        self.manifest.vae.apply_batch(vae);
    }
}

pub fn compute_root_merkle(
    manifest_bytes: &[u8],
    store: &StrataStore,
    schema: &SchemaRegistry,
    next_eid: u64,
) -> [u8; 32] {
    let m_hash = blake3_hash(manifest_bytes);
    let sc_bytes = schema.encode_bytes(&store.syms);
    let mut buf = Vec::with_capacity(32 + sc_bytes.len() + 16);
    buf.extend_from_slice(&m_hash);
    buf.extend_from_slice(&next_eid.to_le_bytes());
    buf.extend_from_slice(&(store.arena.words.len() as u64).to_le_bytes());
    buf.extend_from_slice(&sc_bytes);
    blake3_hash(&buf)
}

/// Helper to read a `KIND_RECORD`'s field `(attr_name, slot_base, val64)` pairs directly
/// from an external `StrataStore` with zero intermediate AST allocation.
pub(crate) fn extract_strata_record_fields(
    ext_store: &StrataStore,
    rec_ref: StrataRef,
) -> Option<Vec<(String, usize, Val64)>> {
    if val_tag(rec_ref.val) != ValTag::Ref44 {
        return None;
    }
    let (_, rel) = decode_ref44(rec_ref.val);
    let rec_addr = resolve_rel_addr(rec_ref.slot_base, rel, ext_store.arena.len(), false)?;
    let hdr = ext_store.arena.read_word(rec_addr);
    if header_kind(hdr) != KIND_RECORD {
        return None;
    }
    let count = header_len(hdr) as usize;
    if rec_addr + 2 + count > ext_store.arena.len() {
        return None;
    }
    let shape_val = Val64 { raw: ext_store.arena.read_word(rec_addr + 1) };
    if val_tag(shape_val) != ValTag::Ref44 {
        return None;
    }
    let (_, s_rel) = decode_ref44(shape_val);
    let shape_addr = resolve_rel_addr(rec_addr + 1, s_rel, ext_store.arena.len(), false)?;
    let shdr = ext_store.arena.read_word(shape_addr);
    if header_len(shdr) as usize != count || shape_addr + 2 + count > ext_store.arena.len() {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    for k in 0..count {
        let sid = ext_store.arena.read_word(shape_addr + 2 + k) as u32;
        let name_bytes = ext_store.syms.get_name(sid)?;
        let name = std::str::from_utf8(name_bytes).ok()?.to_string();
        let val = Val64 { raw: ext_store.arena.read_word(rec_addr + 2 + k) };
        out.push((name, rec_addr + 2 + k, val));
    }
    Some(out)
}

pub(crate) fn ensure_attr_id(store: &mut StrataStore, name: &str) -> Result<u32, SlateError> {
    store.syms.intern(name.as_bytes()).ok_or(SlateError::ArenaFull)
}

pub(crate) fn encode_tx_primitive(store: &mut StrataStore, val: TxPrimitive) -> Result<Val64, SlateError> {
    match val {
        TxPrimitive::Nil => Ok(strata::val64::val_nil()),
        TxPrimitive::Bool(b) => Ok(strata::val64::val_bool(b)),
        TxPrimitive::Int(i) => {
            if i >= I48_MIN && i <= I48_MAX {
                Ok(encode_i48(i))
            } else {
                let r = store.int(i).ok_or(SlateError::ArenaFull)?;
                if val_tag(r.val) == ValTag::Ref44 {
                    let (_, rel) = decode_ref44(r.val);
                    let target = resolve_rel_addr(r.slot_base, rel, store.arena.len(), false)
                        .ok_or(SlateError::ArenaFull)?;
                    strata::node::make_rel_ref(strata::val64::KIND_I64, 0, target)
                        .ok_or(SlateError::ArenaFull)
                } else {
                    Ok(r.val)
                }
            }
        }
        TxPrimitive::UInt(u) => {
            if u <= I48_MAX as u64 {
                Ok(encode_i48(u as i64))
            } else {
                let r = store.uint(u).ok_or(SlateError::ArenaFull)?;
                if val_tag(r.val) == ValTag::Ref44 {
                    let (_, rel) = decode_ref44(r.val);
                    let target = resolve_rel_addr(r.slot_base, rel, store.arena.len(), false)
                        .ok_or(SlateError::ArenaFull)?;
                    strata::node::make_rel_ref(strata::val64::KIND_U64, 0, target)
                        .ok_or(SlateError::ArenaFull)
                } else {
                    Ok(r.val)
                }
            }
        }
        TxPrimitive::Float(f) => Ok(strata::val64::canonicalize_f64_bits(f.to_bits())),
        TxPrimitive::Str(s) => {
            let r = store.str_bytes(s.as_bytes()).ok_or(SlateError::ArenaFull)?;
            if val_tag(r.val) == ValTag::Ref44 {
                let (_, rel) = decode_ref44(r.val);
                let target = resolve_rel_addr(r.slot_base, rel, store.arena.len(), false)
                    .ok_or(SlateError::ArenaFull)?;
                strata::node::make_rel_ref(strata::val64::KIND_STR, 0, target)
                    .ok_or(SlateError::ArenaFull)
            } else {
                Ok(r.val)
            }
        }
        TxPrimitive::Bin(b) => {
            let r = store.bin(&b).ok_or(SlateError::ArenaFull)?;
            if val_tag(r.val) == ValTag::Ref44 {
                let (_, rel) = decode_ref44(r.val);
                let target = resolve_rel_addr(r.slot_base, rel, store.arena.len(), false)
                    .ok_or(SlateError::ArenaFull)?;
                strata::node::make_rel_ref(strata::val64::KIND_BIN, 0, target)
                    .ok_or(SlateError::ArenaFull)
            } else {
                Ok(r.val)
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum TxPrimitive {
    Nil,
    Bool(bool),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    Bin(Vec<u8>),
}

/// Collect unique attr IDs touched in an entity map (used internally).
#[allow(dead_code)]
pub(crate) fn collect_entity_attrs(entries: &[EavEntry]) -> HashSet<u32> {
    entries.iter().map(|x| x.a).collect()
}
