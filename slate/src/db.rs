use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use strata::hash::blake3_hash;
use strata::node::{header_kind, header_len, resolve_rel_addr};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    I48_MAX, I48_MIN, KIND_RECORD, Val64, ValTag, decode_i48, decode_ref44, encode_i48, val_tag,
};
use crate::arena_log::{
    decode_arena_checkpoint, decode_arena_chunk, decode_sym_schema, encode_arena_checkpoint,
    encode_arena_chunk, encode_sym_schema, export_val_from_db, vacuum_store_and_scrub,
};
use crate::block::{AveEntry, EavEntry, OP_ASSERT, PAGE_SIZE, VaeEntry};
use crate::collation::{CollationKey16, cmp_val64_exact, val64_to_key16};
use crate::lsm::{ArenaChunkMeta, BlockCache, Manifest, PageAlloc, coalesce_extents};
use crate::schema::{AttrSchema, AttrTelemetryTable, SchemaRegistry, UniqueMode};
use crate::storage::{
    MemStorage, Storage, StorageError, Superblock, WAL_START_PAGE, encode_superblock,
    select_best_superblock, wal_half_bounds,
};
use crate::wal::{replay_wal, verify_wal_frames};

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
    pub cache: BlockCache,
    pub live_seq: u64,
    pub wal_cursor: u64,
    pub wal_seq: u64,
    pub last_wal_hash: [u8; 32],
    pub wal_arena_watermark: usize,
    pub wal_sym_watermark: usize,
    pub pending_wal_schemas: Vec<(u32, AttrSchema)>,
    pub ckpt_arena_watermark: usize,
    pub wal_scratch: Vec<u8>,
    pub telemetry: Arc<AttrTelemetryTable>,
}

impl SlateDb<MemStorage> {
    pub fn open_in_memory() -> Result<Self, SlateError> {
        Self::open(MemStorage::new())
    }
}

pub(crate) fn page_span(byte_len: usize) -> u64 {
    ((byte_len + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64
}

impl<S: Storage> SlateDb<S> {
    pub fn open(mut storage: S) -> Result<Self, SlateError> {
        let pcount = storage.page_count();
        if pcount < 2 {
            let wal_pages = storage.preferred_wal_pages();
            storage.preallocate_wal(wal_pages)?;
            let mut sb = Superblock::genesis_with_wal_pages(wal_pages);
            let min_data = sb.first_data_page();
            let manifest = Manifest::default();
            let mut store = StrataStore::new();
            store.freeze();
            let schema = SchemaRegistry::new();
            let mut alloc = PageAlloc::new(min_data, min_data, Vec::new());

            let ss_bytes = encode_sym_schema(&store, &schema);
            let ss_page = alloc.alloc_pages(page_span(ss_bytes.len()));
            storage.write_pages_contiguous(ss_page, &ss_bytes)?;

            let m_bytes = manifest.encode_bytes();
            let m_page = alloc.alloc_pages(page_span(m_bytes.len()));
            storage.write_pages_contiguous(m_page, &m_bytes)?;

            sb.next_page = alloc.next_page;
            sb.manifest_page = m_page;
            sb.manifest_len = m_bytes.len() as u32;
            sb.arena_page = ss_page;
            sb.arena_len = ss_bytes.len() as u32;
            sb.root_merkle = compute_root_merkle(&m_bytes, &store, &schema, sb.next_eid);
            let sb_page = encode_superblock(&sb);
            // Write redundant genesis superblock to both slot 0 and slot 1.
            storage.write_page(0, &sb_page)?;
            storage.write_page(1, &sb_page)?;
            storage.sync()?;
            return Ok(Self {
                storage,
                superblock: sb,
                manifest,
                store,
                schema,
                cache: BlockCache::new(),
                live_seq: 0,
                wal_cursor: 0,
                wal_seq: 0,
                last_wal_hash: [0u8; 32],
                wal_arena_watermark: 0,
                wal_sym_watermark: 0,
                pending_wal_schemas: Vec::new(),
                ckpt_arena_watermark: 0,
                wal_scratch: Vec::with_capacity(8192),
                telemetry: Arc::new(AttrTelemetryTable::new()),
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
        let mut sb = select_best_superblock(&slot0, &slot1)
            .ok_or(SlateError::Storage(StorageError::CorruptSuperblock))?;

        let m_bytes = storage.read_pages_contiguous(sb.manifest_page, sb.manifest_len as usize)?;
        let mut manifest =
            Manifest::decode_bytes(&m_bytes).ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;

        let ss_bytes = storage.read_pages_contiguous(sb.arena_page, sb.arena_len as usize)?;
        let (syms, mut schema) =
            decode_sym_schema(&ss_bytes).ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;

        let mut store = StrataStore::new();
        store.syms = syms;
        for c in &manifest.arena_chunks {
            let c_bytes = storage.read_pages_contiguous(c.page_id, c.byte_len as usize)?;
            let words = decode_arena_chunk(&c_bytes, c.word_start)
                .ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;
            if words.len() as u64 != c.word_count {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
            store.arena.words.extend_from_slice(&words);
        }
        let ckpt_arena_watermark = store.arena.words.len();

        let (wal_start, wal_cap) = wal_half_bounds(sb.wal_pages, sb.wal_epoch);
        let replay = replay_wal(
            &storage,
            wal_start,
            wal_cap,
            sb.wal_epoch,
            sb.next_eid,
            &mut store,
            &mut schema,
            &mut manifest,
        );
        sb.next_eid = replay.next_eid;
        store.freeze();

        let live_seq = sb.seq + replay.replayed_txs;
        let wal_arena_watermark = store.arena.words.len();
        let wal_sym_watermark = store.syms.symbols.len();
        Ok(Self {
            storage,
            superblock: sb,
            manifest,
            store,
            schema,
            cache: BlockCache::new(),
            live_seq,
            wal_cursor: replay.wal_cursor,
            wal_seq: replay.wal_seq,
            last_wal_hash: replay.last_wal_hash,
            wal_arena_watermark,
            wal_sym_watermark,
            pending_wal_schemas: Vec::new(),
            ckpt_arena_watermark,
            wal_scratch: Vec::with_capacity(8192),
            telemetry: Arc::new(AttrTelemetryTable::new()),
        })
    }

    pub fn define_attr(&mut self, name: &str, schema: AttrSchema) -> Option<u32> {
        let sid = self.schema.define(&mut self.store.syms, name, schema)?;
        self.pending_wal_schemas.push((sid, schema));
        Some(sid)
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
        self.live_seq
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
        Ok(self.manifest.eav.scan_entity(e, a_opt, &self.storage, &self.cache)?)
    }

    pub fn scan_all_eav(&self) -> Result<Vec<EavEntry>, SlateError> {
        Ok(self.manifest.eav.scan_all_live(&self.storage, &self.cache)?)
    }

    pub fn scan_ave_range(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        hi_k: &CollationKey16,
    ) -> Result<Vec<AveEntry>, SlateError> {
        Ok(self.manifest.ave.scan_range(a, lo_k, 0, hi_k, u64::MAX, &self.storage, &self.cache)?)
    }

    pub fn scan_ave_exact(&self, a: u32, val: Val64) -> Result<Vec<AveEntry>, SlateError> {
        self.telemetry.record_ave_read(a);
        let k = val64_to_key16(&self.store.arena, 0, val);
        let mut out = Vec::new();
        self.manifest.ave.visit_range_live(a, &k, 0, &k, u64::MAX, &self.storage, &self.cache, |_, key16, e, v| {
            let ev = Val64 { raw: v };
            if cmp_val64_exact(&self.store.arena, 0, ev, &key16, 0, val, &k) == 0 {
                out.push(AveEntry { a, key16, e, v, op: crate::block::OP_ASSERT });
            }
            true
        })?;
        Ok(out)
    }

    pub fn find_first_ave_exact(&self, a: u32, val: Val64) -> Result<Option<u64>, SlateError> {
        self.telemetry.record_ave_read(a);
        let k = val64_to_key16(&self.store.arena, 0, val);
        let mut hit = None;
        self.manifest.ave.visit_range_live(a, &k, 0, &k, u64::MAX, &self.storage, &self.cache, |_, key16, e, v| {
            let ev = Val64 { raw: v };
            if cmp_val64_exact(&self.store.arena, 0, ev, &key16, 0, val, &k) == 0 {
                hit = Some(e);
                return false;
            }
            true
        })?;
        Ok(hit)
    }

    pub fn attr_telemetry(&self, attr: &str) -> Option<(u64, u64, u64)> {
        let aid = self.store.syms.lookup(attr.as_bytes())?;
        Some(self.telemetry.snapshot(aid))
    }

    /// Demote write-heavy, zero-AVE-read attributes to `noindex = true` to eliminate
    /// secondary `AVE` write amplification automatically.
    pub fn auto_tune_ave(&mut self, min_writes_for_demote: u64) -> Vec<u32> {
        let mut demoted = Vec::new();
        let aids: Vec<(u32, AttrSchema)> = self.schema.schemas.iter().map(|(&k, &v)| (k, v)).collect();
        for (aid, mut sc) in aids {
            if sc.unique == UniqueMode::None && !sc.noindex {
                let (ave_reads, ave_writes, _) = self.telemetry.snapshot(aid);
                if ave_writes >= min_writes_for_demote && ave_reads == 0 {
                    sc.noindex = true;
                    self.schema.schemas.insert(aid, sc);
                    self.pending_wal_schemas.push((aid, sc));
                    demoted.push(aid);
                }
            }
        }
        demoted
    }

    /// Rebuild `AVE` index for a previously `noindex` attribute from `EAV` and mark it indexed.
    pub fn rebuild_ave_for_attr(&mut self, attr: &str) -> Result<usize, SlateError> {
        let aid = self
            .store
            .syms
            .lookup(attr.as_bytes())
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown attribute: {}", attr)))?;
        let mut entries = Vec::new();
        self.manifest.eav.visit_range_live(0, 0, 0, u64::MAX, u32::MAX, u64::MAX, &self.storage, &self.cache, |e, a, v| {
            if a == aid {
                let k16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: v });
                entries.push(AveEntry { a: aid, key16: k16, e, v, op: OP_ASSERT });
            }
            true
        })?;
        let cnt = entries.len();
        if !entries.is_empty() {
            self.manifest.ave.apply_batch(entries);
        }
        let mut sc = self.schema.get(aid);
        if sc.noindex {
            sc.noindex = false;
            self.schema.schemas.insert(aid, sc);
            self.pending_wal_schemas.push((aid, sc));
        }
        Ok(cnt)
    }

    pub fn scan_ave_attr(&self, a: u32) -> Result<Vec<AveEntry>, SlateError> {
        Ok(self.manifest.ave.scan_attr(a, &self.storage, &self.cache)?)
    }

    pub fn scan_vae(&self, v_ref: u64, a_opt: Option<u32>) -> Result<Vec<VaeEntry>, SlateError> {
        Ok(self.manifest.vae.scan_ref(v_ref, a_opt, &self.storage, &self.cache)?)
    }

    /// Persist memtables, trigger incremental compaction, write incremental Arena chunk +
    /// Manifest (with two-generation free-page recycling) + alternating hash-chained
    /// Superblock, and issue durable `sync()`.
    pub fn flush_and_commit(&mut self) -> Result<(), SlateError> {
        self.store.freeze();
        let min_data = self.superblock.first_data_page();
        // Allocate ONLY from `free_extents` (freed in <= N-2), preserving N-1 pages on crash.
        let mut alloc = PageAlloc::new(
            self.superblock.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        let old_quarantine = std::mem::take(&mut self.manifest.quarantine_extents);

        self.manifest.eav.flush_mem(&mut alloc, &mut self.storage, &self.cache)?;
        self.manifest.ave.flush_mem(&mut alloc, &mut self.storage, &self.cache)?;
        self.manifest.vae.flush_mem(&mut alloc, &mut self.storage, &self.cache)?;

        let dead_eav = self.manifest.eav.maybe_compact(&mut alloc, &mut self.storage, &self.cache, false)?;
        let dead_ave = self.manifest.ave.maybe_compact(&mut alloc, &mut self.storage, &self.cache, false)?;
        let dead_vae = self.manifest.vae.maybe_compact(&mut alloc, &mut self.storage, &self.cache, false)?;

        // Incremental Arena chunk for words appended since the last checkpoint.
        if self.store.arena.words.len() > self.ckpt_arena_watermark {
            let start = self.ckpt_arena_watermark;
            let new_words = &self.store.arena.words[start..];
            let c_bytes = encode_arena_chunk(start as u64, new_words);
            let c_page = alloc.alloc_pages(page_span(c_bytes.len()));
            self.storage.write_pages_contiguous(c_page, &c_bytes)?;
            self.manifest.arena_chunks.push(ArenaChunkMeta {
                page_id: c_page,
                byte_len: c_bytes.len() as u32,
                word_start: start as u64,
                word_count: new_words.len() as u64,
            });
        }

        let ss_bytes = encode_sym_schema(&self.store, &self.schema);
        let ss_page = alloc.alloc_pages(page_span(ss_bytes.len()));
        self.storage.write_pages_contiguous(ss_page, &ss_bytes)?;

        // Quarantine pages superseded by this checkpoint for 1 checkpoint generation.
        let mut new_quarantine: Vec<(u64, u64)> = Vec::new();
        for p in dead_eav.into_iter().chain(dead_ave).chain(dead_vae) {
            new_quarantine.push((p, 1));
        }
        if self.superblock.manifest_page >= min_data && self.superblock.manifest_len > 0 {
            new_quarantine.push((self.superblock.manifest_page, page_span(self.superblock.manifest_len as usize)));
        }
        if self.superblock.arena_page >= min_data && self.superblock.arena_len > 0 {
            new_quarantine.push((self.superblock.arena_page, page_span(self.superblock.arena_len as usize)));
        }
        coalesce_extents(&mut new_quarantine, min_data);

        // Estimate Manifest page span before allocating `m_page`, then finalize `free_extents`.
        self.manifest.free_extents = alloc.free_extents.clone();
        self.manifest.free_extents.extend_from_slice(&old_quarantine);
        coalesce_extents(&mut self.manifest.free_extents, min_data);
        self.manifest.quarantine_extents = new_quarantine;
        let est_bytes = self.manifest.encode_bytes();
        let est_pages = page_span(est_bytes.len() + 64);
        let mut m_page = alloc.alloc_pages(est_pages);

        self.manifest.free_extents = alloc.free_extents;
        self.manifest.free_extents.extend_from_slice(&old_quarantine);
        coalesce_extents(&mut self.manifest.free_extents, min_data);
        let m_bytes = self.manifest.encode_bytes();
        if page_span(m_bytes.len()) > est_pages {
            m_page = alloc.next_page.max(min_data);
            alloc.next_page = m_page + page_span(m_bytes.len());
        }
        self.storage.write_pages_contiguous(m_page, &m_bytes)?;
        self.storage.sync()?;

        let old_sb_bytes = encode_superblock(&self.superblock);
        let prev_commit_hash = blake3_hash(&old_sb_bytes);
        let root_merkle = compute_root_merkle(&m_bytes, &self.store, &self.schema, self.superblock.next_eid);

        self.superblock.seq = self.live_seq;
        self.superblock.wal_epoch += 1;
        self.superblock.next_page = alloc.next_page;
        self.superblock.manifest_page = m_page;
        self.superblock.manifest_len = m_bytes.len() as u32;
        self.superblock.arena_page = ss_page;
        self.superblock.arena_len = ss_bytes.len() as u32;
        self.superblock.prev_commit_hash = prev_commit_hash;
        self.superblock.root_merkle = root_merkle;

        let sb_page = encode_superblock(&self.superblock);
        self.storage.write_page(self.superblock.slot_page(), &sb_page)?;
        self.storage.sync()?;

        self.wal_cursor = 0;
        self.wal_seq = 0;
        self.last_wal_hash = [0u8; 32];
        self.ckpt_arena_watermark = self.store.arena.words.len();
        self.wal_arena_watermark = self.store.arena.words.len();
        self.wal_sym_watermark = self.store.syms.symbols.len();
        self.pending_wal_schemas.clear();
        Ok(())
    }

    /// Full compaction + cryptographic secure scrub of retracted datoms, dead LSM blocks,
    /// unreachable arena words, superseded manifest/arena pages, and WAL pages.
    pub fn compact_scrub(&mut self) -> Result<(), SlateError> {
        let min_data = self.superblock.first_data_page();
        let mut alloc = PageAlloc::new(
            self.superblock.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        let old_quarantine = std::mem::take(&mut self.manifest.quarantine_extents);
        let mut pages_to_wipe: Vec<(u64, u64)> = Vec::new();
        pages_to_wipe.extend_from_slice(&old_quarantine);

        for p in self.manifest.eav.compact_all(&mut alloc, &mut self.storage, &self.cache, false)? {
            pages_to_wipe.push((p, 1));
        }
        for p in self.manifest.ave.compact_all(&mut alloc, &mut self.storage, &self.cache, false)? {
            pages_to_wipe.push((p, 1));
        }
        for p in self.manifest.vae.compact_all(&mut alloc, &mut self.storage, &self.cache, false)? {
            pages_to_wipe.push((p, 1));
        }

        // Collect all live EAV entries and vacuum the STRATA Arena
        let live_eav = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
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
                for m in &self.manifest.eav.l2 {
                    self.cache.remove_eav(m.page_id);
                    pages_to_wipe.push((m.page_id, 1));
                }
                for m in &self.manifest.ave.l2 {
                    self.cache.remove_ave(m.page_id);
                    pages_to_wipe.push((m.page_id, 1));
                }
                self.manifest.eav.l2.clear();
                self.manifest.ave.l2.clear();
                self.manifest.eav.apply_batch(new_eav);
                self.manifest.ave.apply_batch(new_ave);
                for p in self.manifest.eav.compact_all(&mut alloc, &mut self.storage, &self.cache, false)? {
                    pages_to_wipe.push((p, 1));
                }
                for p in self.manifest.ave.compact_all(&mut alloc, &mut self.storage, &self.cache, false)? {
                    pages_to_wipe.push((p, 1));
                }
            }
        }

        // Old arena chunks + old manifest + old sym_schema will be wiped after Superblock flip.
        for c in std::mem::take(&mut self.manifest.arena_chunks) {
            pages_to_wipe.push((c.page_id, page_span(c.byte_len as usize)));
        }
        let min_data = self.superblock.first_data_page();
        if self.superblock.manifest_page >= min_data && self.superblock.manifest_len > 0 {
            pages_to_wipe.push((self.superblock.manifest_page, page_span(self.superblock.manifest_len as usize)));
        }
        if self.superblock.arena_page >= min_data && self.superblock.arena_len > 0 {
            pages_to_wipe.push((self.superblock.arena_page, page_span(self.superblock.arena_len as usize)));
        }

        // Write single clean vacuumed ArenaChunk
        if !self.store.arena.words.is_empty() {
            let c_bytes = encode_arena_chunk(0, &self.store.arena.words);
            let c_page = alloc.alloc_pages(page_span(c_bytes.len()));
            self.storage.write_pages_contiguous(c_page, &c_bytes)?;
            self.manifest.arena_chunks.push(ArenaChunkMeta {
                page_id: c_page,
                byte_len: c_bytes.len() as u32,
                word_start: 0,
                word_count: self.store.arena.words.len() as u64,
            });
        }

        let ss_bytes = encode_sym_schema(&self.store, &self.schema);
        let ss_page = alloc.alloc_pages(page_span(ss_bytes.len()));
        self.storage.write_pages_contiguous(ss_page, &ss_bytes)?;

        // Also wipe any unused free_extents and include all wiped pages back into free_extents.
        pages_to_wipe.extend_from_slice(&alloc.free_extents);
        coalesce_extents(&mut pages_to_wipe, min_data);

        self.manifest.free_extents.clear();
        self.manifest.quarantine_extents = pages_to_wipe.clone();
        let m_bytes = self.manifest.encode_bytes();
        let m_page = alloc.alloc_pages(page_span(m_bytes.len()));
        self.storage.write_pages_contiguous(m_page, &m_bytes)?;
        self.storage.sync()?;

        let old_sb_bytes = encode_superblock(&self.superblock);
        let prev_commit_hash = blake3_hash(&old_sb_bytes);
        let root_merkle = compute_root_merkle(&m_bytes, &self.store, &self.schema, self.superblock.next_eid);

        self.superblock.seq = self.live_seq;
        self.superblock.wal_epoch += 1;
        self.superblock.next_page = alloc.next_page;
        self.superblock.manifest_page = m_page;
        self.superblock.manifest_len = m_bytes.len() as u32;
        self.superblock.arena_page = ss_page;
        self.superblock.arena_len = ss_bytes.len() as u32;
        self.superblock.prev_commit_hash = prev_commit_hash;
        self.superblock.root_merkle = root_merkle;

        let sb_page = encode_superblock(&self.superblock);
        self.storage.write_page(self.superblock.slot_page(), &sb_page)?;
        self.storage.sync()?;

        // Now that the new Superblock is durable, securely wipe all dead pages and the entire WAL ring!
        for (sp, cnt) in pages_to_wipe {
            self.storage.secure_wipe_pages(sp, cnt)?;
        }
        let wal_wipe = self.storage.page_count().saturating_sub(WAL_START_PAGE).min(self.superblock.wal_pages);
        if wal_wipe > 0 {
            self.storage.secure_wipe_pages(WAL_START_PAGE, wal_wipe)?;
        }
        self.storage.sync()?;

        self.wal_cursor = 0;
        self.wal_seq = 0;
        self.last_wal_hash = [0u8; 32];
        self.ckpt_arena_watermark = self.store.arena.words.len();
        self.wal_arena_watermark = self.store.arena.words.len();
        self.wal_sym_watermark = self.store.syms.symbols.len();
        self.pending_wal_schemas.clear();
        Ok(())
    }

    /// Deep integrity verification across superblock, manifest, arena chunks, sym/schema,
    /// and every reachable EAV/AVE/VAE block checksum.
    pub fn verify_all_checksums(&self) -> Result<(), SlateError> {
        let ss_bytes = self
            .storage
            .read_pages_contiguous(self.superblock.arena_page, self.superblock.arena_len as usize)?;
        if decode_sym_schema(&ss_bytes).is_none() {
            return Err(SlateError::Storage(StorageError::ChecksumMismatch));
        }
        for c in &self.manifest.arena_chunks {
            let c_bytes = self.storage.read_pages_contiguous(c.page_id, c.byte_len as usize)?;
            if decode_arena_chunk(&c_bytes, c.word_start).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        let (wal_start, wal_cap) = wal_half_bounds(self.superblock.wal_pages, self.superblock.wal_epoch);
        verify_wal_frames(&self.storage, wal_start, wal_cap, self.superblock.wal_epoch, self.wal_seq)?;
        for run in &self.manifest.eav.l0 {
            for m in run { self.cache.get_eav(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.eav.l1 { self.cache.get_eav(&self.storage, m.page_id)?; }
        for m in &self.manifest.eav.l2 { self.cache.get_eav(&self.storage, m.page_id)?; }
        for run in &self.manifest.ave.l0 {
            for m in run { self.cache.get_ave(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.ave.l1 { self.cache.get_ave(&self.storage, m.page_id)?; }
        for m in &self.manifest.ave.l2 { self.cache.get_ave(&self.storage, m.page_id)?; }
        for run in &self.manifest.vae.l0 {
            for m in run { self.cache.get_vae(&self.storage, m.page_id)?; }
        }
        for m in &self.manifest.vae.l1 { self.cache.get_vae(&self.storage, m.page_id)?; }
        for m in &self.manifest.vae.l2 { self.cache.get_vae(&self.storage, m.page_id)?; }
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

pub fn compute_root_merkle_parts(
    manifest_bytes: &[u8],
    sc_bytes: &[u8],
    next_eid: u64,
    arena_words_len: usize,
) -> [u8; 32] {
    let m_hash = blake3_hash(manifest_bytes);
    let mut buf = Vec::with_capacity(32 + sc_bytes.len() + 16);
    buf.extend_from_slice(&m_hash);
    buf.extend_from_slice(&next_eid.to_le_bytes());
    buf.extend_from_slice(&(arena_words_len as u64).to_le_bytes());
    buf.extend_from_slice(sc_bytes);
    blake3_hash(&buf)
}

pub fn compute_root_merkle(
    manifest_bytes: &[u8],
    store: &StrataStore,
    schema: &SchemaRegistry,
    next_eid: u64,
) -> [u8; 32] {
    let sc_bytes = schema.encode_bytes(&store.syms);
    compute_root_merkle_parts(manifest_bytes, &sc_bytes, next_eid, store.arena.words.len())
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

#[inline]
pub(crate) fn encode_i64_to_db(store: &mut StrataStore, i: i64) -> Result<Val64, SlateError> {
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

#[inline]
pub(crate) fn encode_u64_to_db(store: &mut StrataStore, u: u64) -> Result<Val64, SlateError> {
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

#[inline]
pub(crate) fn encode_str_bytes_to_db(store: &mut StrataStore, bytes: &[u8]) -> Result<Val64, SlateError> {
    let r = store.str_bytes(bytes).ok_or(SlateError::ArenaFull)?;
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

#[inline]
pub(crate) fn encode_bin_bytes_to_db(store: &mut StrataStore, bytes: &[u8]) -> Result<Val64, SlateError> {
    let r = store.bin(bytes).ok_or(SlateError::ArenaFull)?;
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

pub(crate) fn encode_tx_primitive(store: &mut StrataStore, val: TxPrimitive) -> Result<Val64, SlateError> {
    match val {
        TxPrimitive::Nil => Ok(strata::val64::val_nil()),
        TxPrimitive::Bool(b) => Ok(strata::val64::val_bool(b)),
        TxPrimitive::Int(i) => encode_i64_to_db(store, i),
        TxPrimitive::UInt(u) => encode_u64_to_db(store, u),
        TxPrimitive::Float(f) => Ok(strata::val64::canonicalize_f64_bits(f.to_bits())),
        TxPrimitive::Str(s) => encode_str_bytes_to_db(store, s.as_bytes()),
        TxPrimitive::Bin(b) => encode_bin_bytes_to_db(store, &b),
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
