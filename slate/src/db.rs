use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use strata::hash::blake3_hash;
use strata::node::{header_kind, header_len, resolve_rel_addr};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{
    I48_MAX, I48_MIN, KIND_EXT, KIND_RECORD, Val64, ValTag, decode_i48, decode_ref44, encode_i48,
    val_tag,
};
use crate::arena_log::{
    decode_arena_checkpoint, decode_arena_chunk, decode_sym_schema, encode_arena_checkpoint,
    encode_arena_chunk, encode_sym_schema, export_val_from_db, vacuum_store_and_scrub,
};
use crate::blob::{
    BLOB_INLINE_THRESHOLD, BlobManifestEntry, BlobRef, alloc_blob_ref_in_store,
    read_blob_ref_from_arena,
};
use crate::block::{AveEntry, EavEntry, OP_ASSERT, OP_RETRACT, PAGE_SIZE, VaeEntry};
use crate::collation::{CollationKey16, RANK_BIN, RANK_STR, cmp_val64_exact, val64_to_key16};
use crate::long_key::LONG_KEY_MIN_LEN;
use crate::lsm::{
    ArenaChunkMeta, BlockCache, ColumnarSegmentMeta, Manifest, PageAlloc, RoaringAttrEntry,
    RoaringAttrIndex, TimeEpochMeta, WideChunkMeta, WideGroupSchema, coalesce_extents,
    decode_columnar_segment, decode_wide_chunk, encode_columnar_segment, encode_wide_chunk,
};
use crate::roaring::RoaringBitmap;
use crate::schema::{AttrSchema, AttrTelemetryTable, Cardinality, SchemaRegistry, UniqueMode};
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
    pub roaring: Arc<RoaringAttrIndex>,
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
    pub pending_wal_blobs: Vec<BlobManifestEntry>,
    pub ckpt_arena_watermark: usize,
    pub wal_scratch: Vec<u8>,
    pub telemetry: Arc<AttrTelemetryTable>,
    pub roaring: Arc<RoaringAttrIndex>,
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
                pending_wal_blobs: Vec::new(),
                ckpt_arena_watermark: 0,
                wal_scratch: Vec::with_capacity(8192),
                telemetry: Arc::new(AttrTelemetryTable::new()),
                roaring: Arc::new(RoaringAttrIndex::default()),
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
        if replay.max_blob_end_page > sb.next_page {
            sb.next_page = replay.max_blob_end_page;
        }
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
            pending_wal_blobs: Vec::new(),
            ckpt_arena_watermark,
            wal_scratch: Vec::with_capacity(8192),
            telemetry: Arc::new(AttrTelemetryTable::new()),
            roaring: Arc::new(RoaringAttrIndex::default()),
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
            roaring: Arc::clone(&self.roaring),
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
        self.telemetry.record_ave_point_read(a);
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
        self.telemetry.record_ave_point_read(a);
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

    /// True if persisted `columnar_segments` and `wide_chunks` match the exact live DB state.
    #[inline]
    pub fn is_columnar_fresh(&self) -> bool {
        !self.manifest.columnar_segments.is_empty()
            && self.live_seq == self.manifest.columnar_seq
            && self.manifest.eav.mem.is_empty()
    }

    /// Attributes that should get Split-Block Bloom Filters on `AVE` L1/L2 blocks:
    /// unique attributes or attributes that have actually received point-equality reads.
    pub fn ave_bloom_attrs(&self) -> HashSet<u32> {
        let mut s = HashSet::new();
        for (&aid, sc) in &self.schema.schemas {
            if sc.unique != UniqueMode::None || self.telemetry.ave_point_reads(aid) > 0 {
                s.insert(aid);
            }
        }
        s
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
                    self.manifest.auto_demoted_ave.insert(aid);
                    demoted.push(aid);
                }
            }
        }
        demoted
    }

    /// Rebuild `AVE` index for a previously `noindex` attribute ID from `EAV` and mark it indexed.
    pub fn rebuild_ave_for_attr_id(&mut self, aid: u32) -> Result<usize, SlateError> {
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
        self.manifest.auto_demoted_ave.remove(&aid);
        Ok(cnt)
    }

    /// Rebuild `AVE` index for a previously `noindex` attribute from `EAV` and mark it indexed.
    pub fn rebuild_ave_for_attr(&mut self, attr: &str) -> Result<usize, SlateError> {
        let aid = self
            .store
            .syms
            .lookup(attr.as_bytes())
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown attribute: {}", attr)))?;
        self.rebuild_ave_for_attr_id(aid)
    }

    pub fn has_demoted_ave_with_reads(&self) -> bool {
        self.manifest
            .auto_demoted_ave
            .iter()
            .any(|&aid| self.telemetry.snapshot(aid).0 > 0)
    }

    /// Stage 2 self-driving AVE maintenance:
    /// 1) Lazily rebuild any auto-demoted attribute that has now received AVE reads.
    /// 2) Automatically demote write-heavy (`>= 4096` writes) attributes with zero AVE reads.
    pub fn self_drive_adaptive_ave(&mut self) -> Result<(Vec<u32>, Vec<u32>), SlateError> {
        const AUTO_AVE_DEMOTE_WRITES: u64 = 4096;
        let mut rebuilt = Vec::new();
        let demoted_list: Vec<u32> = self.manifest.auto_demoted_ave.iter().copied().collect();
        for aid in demoted_list {
            if self.telemetry.snapshot(aid).0 > 0 {
                self.rebuild_ave_for_attr_id(aid)?;
                rebuilt.push(aid);
            }
        }
        let demoted = self.auto_tune_ave(AUTO_AVE_DEMOTE_WRITES);
        Ok((demoted, rebuilt))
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
        let _ = self.self_drive_adaptive_ave()?;
        let bloom_attrs = self.ave_bloom_attrs();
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
        let dead_ave = self.manifest.ave.maybe_compact_selective(&mut alloc, &mut self.storage, &self.cache, false, Some(&bloom_attrs))?;
        let dead_vae = self.manifest.vae.maybe_compact(&mut alloc, &mut self.storage, &self.cache, false)?;

        // Stage 2: automatically refresh sketches, columnar codecs, Roaring bitmaps,
        // and wide-chunk co-location on initial bulk flush or L1/L2 compaction.
        let mut extra_quarantine: Vec<(u64, u64)> = Vec::new();
        let build_col_wide = !dead_eav.is_empty() || self.manifest.columnar_segments.is_empty();
        if build_col_wide || self.manifest.sketches.is_empty() {
            self.self_drive_after_flush(&mut alloc, build_col_wide, &mut extra_quarantine)?;
        }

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
        let mut blob_secure_wipes: Vec<(u64, u64)> = Vec::new();
        for (bp, bspan, secure_wipe) in std::mem::take(&mut self.manifest.blobs.quarantine) {
            new_quarantine.push((bp, bspan));
            if secure_wipe {
                blob_secure_wipes.push((bp, bspan));
            }
        }
        new_quarantine.extend_from_slice(&extra_quarantine);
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

        if !blob_secure_wipes.is_empty() {
            for (bp, bspan) in blob_secure_wipes {
                self.storage.secure_wipe_pages(bp, bspan)?;
            }
            self.storage.sync()?;
        }

        self.wal_cursor = 0;
        self.wal_seq = 0;
        self.last_wal_hash = [0u8; 32];
        self.ckpt_arena_watermark = self.store.arena.words.len();
        self.wal_arena_watermark = self.store.arena.words.len();
        self.wal_sym_watermark = self.store.syms.symbols.len();
        self.pending_wal_schemas.clear();
        self.pending_wal_blobs.clear();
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
                self.manifest.long_keys = crate::long_key::LongKeyIndex::new();
                for ent in &new_ave {
                    if ent.key16.bytes[15] >= 15
                        && (ent.key16.bytes[0] == RANK_STR || ent.key16.bytes[0] == RANK_BIN)
                    {
                        if let Some(bytes) = strata::canon_key::read_str_or_bin_bytes(
                            &self.store.arena,
                            0,
                            Val64 { raw: ent.v },
                        ) {
                            self.manifest.long_keys.insert(ent.a, ent.key16.bytes[0], bytes, ent.e, ent.v);
                        }
                    }
                }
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

        for (bp, bspan, _) in std::mem::take(&mut self.manifest.blobs.quarantine) {
            pages_to_wipe.push((bp, bspan));
        }
        // Old arena chunks + columnar segments + wide chunks + old manifest + old sym_schema will be wiped after Superblock flip.
        for c in std::mem::take(&mut self.manifest.arena_chunks) {
            pages_to_wipe.push((c.page_id, page_span(c.byte_len as usize)));
        }
        for seg in std::mem::take(&mut self.manifest.columnar_segments) {
            pages_to_wipe.push((seg.page_id, page_span(seg.byte_len as usize)));
        }
        for wc in std::mem::take(&mut self.manifest.wide_chunks) {
            pages_to_wipe.push((wc.page_id, page_span(wc.byte_len as usize)));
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
        self.pending_wal_blobs.clear();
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
        let mut page = [0u8; PAGE_SIZE];
        for run in &self.manifest.eav.l0 {
            for m in run {
                self.storage.read_page(m.page_id, &mut page)?;
                if crate::block::decode_eav_block(&page).is_none() {
                    return Err(SlateError::Storage(StorageError::ChecksumMismatch));
                }
            }
        }
        for m in &self.manifest.eav.l1 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_eav_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for m in &self.manifest.eav.l2 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_eav_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for run in &self.manifest.ave.l0 {
            for m in run {
                self.storage.read_page(m.page_id, &mut page)?;
                if crate::block::decode_ave_block(&page).is_none() {
                    return Err(SlateError::Storage(StorageError::ChecksumMismatch));
                }
            }
        }
        for m in &self.manifest.ave.l1 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_ave_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for m in &self.manifest.ave.l2 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_ave_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for run in &self.manifest.vae.l0 {
            for m in run {
                self.storage.read_page(m.page_id, &mut page)?;
                if crate::block::decode_vae_block(&page).is_none() {
                    return Err(SlateError::Storage(StorageError::ChecksumMismatch));
                }
            }
        }
        for m in &self.manifest.vae.l1 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_vae_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for m in &self.manifest.vae.l2 {
            self.storage.read_page(m.page_id, &mut page)?;
            if crate::block::decode_vae_block(&page).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for seg in &self.manifest.columnar_segments {
            let bytes = self.storage.read_pages_contiguous(seg.page_id, seg.byte_len as usize)?;
            if decode_columnar_segment(&bytes).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        for wc in &self.manifest.wide_chunks {
            let expected_cols = self
                .manifest
                .wide_groups
                .iter()
                .find(|g| g.group_id == wc.group_id)
                .map(|g| g.attr_ids.len() + 1)
                .ok_or_else(|| SlateError::CorruptState("missing wide group schema".into()))?;
            let bytes = self.storage.read_pages_contiguous(wc.page_id, wc.byte_len as usize)?;
            if decode_wide_chunk(&bytes, expected_cols).is_none() {
                return Err(SlateError::Storage(StorageError::ChecksumMismatch));
            }
        }
        self.manifest.blobs.verify_all(&self.storage)?;
        Ok(())
    }

    // ========================================================================
    // M4.2: Roaring Bitmap Index, Columnar Compression, Time Epochs, Wide Groups
    // ========================================================================

    pub fn build_roaring_for_attr(&mut self, attr: &str) -> Result<usize, SlateError> {
        let aid = self
            .attr_id(attr)
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown attr {attr}")))?;
        let mut entry = RoaringAttrEntry::default();
        self.manifest.eav.scan_all_live(&self.storage, &self.cache)?
            .into_iter()
            .filter(|ent| ent.a == aid)
            .for_each(|ent| {
                if ent.e > u32::MAX as u64 {
                    entry.overflow_eids = true;
                } else {
                    let v = Val64 { raw: ent.v };
                    let k = val64_to_key16(&self.store.arena, 0, v);
                    let exact = is_key16_exact(&self.store.arena, v);
                    let slot = entry.by_key.entry(k.bytes).or_insert_with(|| (RoaringBitmap::new(), exact));
                    slot.0.insert(ent.e as u32);
                    if !exact {
                        slot.1 = false;
                    }
                }
            });
        let distinct = entry.by_key.len();
        Arc::make_mut(&mut self.roaring).attrs.insert(aid, entry);
        Ok(distinct)
    }

    pub fn auto_tune_roaring(&mut self, max_distinct: usize, min_rows: usize) -> Result<Vec<u32>, SlateError> {
        let live = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
        let mut by_attr: HashMap<u32, (usize, HashMap<[u8; 16], (RoaringBitmap, bool)>, bool)> = HashMap::new();
        for ent in live {
            let slot = by_attr.entry(ent.a).or_insert_with(|| (0, HashMap::new(), false));
            slot.0 += 1;
            if ent.e > u32::MAX as u64 {
                slot.2 = true;
                continue;
            }
            if slot.1.len() <= max_distinct {
                let v = Val64 { raw: ent.v };
                let k = val64_to_key16(&self.store.arena, 0, v);
                let exact = is_key16_exact(&self.store.arena, v);
                let bslot = slot.1.entry(k.bytes).or_insert_with(|| (RoaringBitmap::new(), exact));
                bslot.0.insert(ent.e as u32);
                if !exact {
                    bslot.1 = false;
                }
            }
        }
        let mut enabled = Vec::new();
        let roaring = Arc::make_mut(&mut self.roaring);
        for (aid, (cnt, by_key, overflow)) in by_attr {
            if !overflow && cnt >= min_rows && !by_key.is_empty() && by_key.len() <= max_distinct {
                roaring.attrs.insert(aid, RoaringAttrEntry { by_key, overflow_eids: false });
                enabled.push(aid);
            }
        }
        Ok(enabled)
    }

    pub fn compact_columnar(&mut self) -> Result<usize, SlateError> {
        self.flush_and_commit()?;
        let min_data = self.superblock.first_data_page();
        let mut alloc = PageAlloc::new(
            self.superblock.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        for old_seg in std::mem::take(&mut self.manifest.columnar_segments) {
            self.manifest
                .quarantine_extents
                .push((old_seg.page_id, page_span(old_seg.byte_len as usize)));
        }

        let live = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
        let mut by_attr: HashMap<u32, Vec<(u64, u64)>> = HashMap::new();
        for ent in live {
            by_attr.entry(ent.a).or_default().push((ent.e, ent.v));
        }

        let mut new_segs = Vec::new();
        let mut aids: Vec<u32> = by_attr.keys().copied().collect();
        aids.sort_unstable();
        for aid in aids {
            let mut pairs = by_attr.remove(&aid).unwrap_or_default();
            pairs.sort_unstable_by_key(|p| p.0);
            for chunk in pairs.chunks(65536) {
                let mut e_vals = Vec::with_capacity(chunk.len());
                let mut v_vals = Vec::with_capacity(chunk.len());
                let mut min_e = u64::MAX;
                let mut max_e = 0u64;
                let mut min_k = CollationKey16 { bytes: [0xFFu8; 16] };
                let mut max_k = CollationKey16 { bytes: [0u8; 16] };
                let mut min_i64 = i64::MAX;
                let mut max_i64 = i64::MIN;
                let mut all_i64 = true;
                for &(e, v_raw) in chunk {
                    e_vals.push(e);
                    v_vals.push(v_raw);
                    if e < min_e { min_e = e; }
                    if e > max_e { max_e = e; }
                    let val = Val64 { raw: v_raw };
                    let k = val64_to_key16(&self.store.arena, 0, val);
                    if crate::collation::cmp_key16(&k, &min_k) < 0 { min_k = k; }
                    if crate::collation::cmp_key16(&k, &max_k) > 0 { max_k = k; }
                    if all_i64 {
                        if let Some(iv) = extract_i64_from_val(&self.store.arena, val) {
                            if iv < min_i64 { min_i64 = iv; }
                            if iv > max_i64 { max_i64 = iv; }
                        } else {
                            all_i64 = false;
                        }
                    }
                }
                let (bytes, codec_e, codec_v) = encode_columnar_segment(&e_vals, &v_vals);
                let page_id = alloc.alloc_pages(page_span(bytes.len()));
                self.storage.write_pages_contiguous(page_id, &bytes)?;
                new_segs.push(ColumnarSegmentMeta {
                    aid,
                    count: chunk.len() as u32,
                    min_e,
                    max_e,
                    min_k,
                    max_k,
                    min_i64: if all_i64 { min_i64 } else { 0 },
                    max_i64: if all_i64 { max_i64 } else { 0 },
                    has_i64_bounds: all_i64,
                    page_id,
                    byte_len: bytes.len() as u32,
                    raw_bytes: (chunk.len() * 16) as u32,
                    codec_e,
                    codec_v,
                });
            }
        }
        let seg_count = new_segs.len();
        self.manifest.columnar_segments = new_segs;
        self.manifest.columnar_seq = self.live_seq;
        self.rebuild_sketches_in_memory()?;
        self.persist_manifest_and_superblock(alloc)?;
        Ok(seg_count)
    }

    /// Stage 2 self-driving post-flush maintenance:
    /// In a single live `EAV` pass, refreshes HLL64 + EquiDepthHist sketches and (when
    /// `live >= 1024` and `build_col_wide` is true) builds auto-codec columnar segments,
    /// auto-tuned Roaring bitmap indexes, and auto-discovered `>= 90%` wide chunks.
    pub(crate) fn self_drive_after_flush(
        &mut self,
        alloc: &mut PageAlloc,
        build_col_wide: bool,
        quarantine_out: &mut Vec<(u64, u64)>,
    ) -> Result<(), SlateError> {
        use crate::sketch::{AttrSketch, EquiDepthHist, HyperLogLog64};
        let live = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
        if live.len() < 256 {
            return Ok(());
        }

        // 1. Always refresh HLL64 + EquiDepthHist sketches when corpus >= 256 datoms
        let mut by_attr_sk: HashMap<u32, (HyperLogLog64, HyperLogLog64, Vec<[u8; 16]>, u64)> =
            HashMap::new();
        for ent in &live {
            let k = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
            let slot = by_attr_sk
                .entry(ent.a)
                .or_insert_with(|| (HyperLogLog64::new(), HyperLogLog64::new(), Vec::new(), 0));
            slot.0.observe_u64(ent.e);
            slot.1.observe_bytes(&k.bytes);
            slot.2.push(k.bytes);
            slot.3 += 1;
        }
        let mut new_sketches = std::collections::BTreeMap::new();
        for (aid, (hll_e, hll_v, mut keys, total_rows)) in by_attr_sk {
            keys.sort_unstable();
            let hist_v = EquiDepthHist::build_from_sorted(&keys);
            new_sketches.insert(
                aid,
                AttrSketch {
                    hll_e,
                    hll_v,
                    hist_v,
                    total_rows,
                },
            );
        }
        self.manifest.sketches = new_sketches;

        if !build_col_wide || live.len() < 1024 || self.live_seq == self.manifest.columnar_seq {
            return Ok(());
        }

        // 2. Build columnar segments (auto-selecting best Verus codec) + Roaring bitmaps + Wide chunks
        for old_seg in std::mem::take(&mut self.manifest.columnar_segments) {
            quarantine_out.push((old_seg.page_id, page_span(old_seg.byte_len as usize)));
        }
        for old_wc in std::mem::take(&mut self.manifest.wide_chunks) {
            quarantine_out.push((old_wc.page_id, page_span(old_wc.byte_len as usize)));
        }

        let mut by_attr: HashMap<u32, Vec<(u64, u64)>> = HashMap::new();
        let mut by_entity: HashMap<u64, HashMap<u32, u64>> = HashMap::new();
        let mut roaring_by_attr: HashMap<u32, (usize, HashMap<[u8; 16], (RoaringBitmap, bool)>, bool)> =
            HashMap::new();

        for ent in &live {
            by_attr.entry(ent.a).or_default().push((ent.e, ent.v));
            by_entity.entry(ent.e).or_default().insert(ent.a, ent.v);
            let rslot = roaring_by_attr
                .entry(ent.a)
                .or_insert_with(|| (0, HashMap::new(), false));
            rslot.0 += 1;
            if ent.e > u32::MAX as u64 {
                rslot.2 = true;
            } else if rslot.1.len() <= 64 {
                let v = Val64 { raw: ent.v };
                let k = val64_to_key16(&self.store.arena, 0, v);
                let exact = is_key16_exact(&self.store.arena, v);
                let bslot = rslot
                    .1
                    .entry(k.bytes)
                    .or_insert_with(|| (RoaringBitmap::new(), exact));
                bslot.0.insert(ent.e as u32);
                if !exact {
                    bslot.1 = false;
                }
            }
        }

        let roaring = Arc::make_mut(&mut self.roaring);
        for (aid, (cnt, by_key, overflow)) in roaring_by_attr {
            if !overflow && cnt >= 256 && !by_key.is_empty() && by_key.len() <= 64 && by_key.len() * 8 < cnt {
                roaring
                    .attrs
                    .insert(aid, RoaringAttrEntry { by_key, overflow_eids: false });
            }
        }

        let mut new_segs = Vec::new();
        let mut aids: Vec<u32> = by_attr.keys().copied().collect();
        aids.sort_unstable();
        for aid in aids {
            let mut pairs = by_attr.remove(&aid).unwrap_or_default();
            pairs.sort_unstable_by_key(|p| p.0);
            for chunk in pairs.chunks(65536) {
                let mut e_vals = Vec::with_capacity(chunk.len());
                let mut v_vals = Vec::with_capacity(chunk.len());
                let mut min_e = u64::MAX;
                let mut max_e = 0u64;
                let mut min_k = CollationKey16 { bytes: [0xFFu8; 16] };
                let mut max_k = CollationKey16 { bytes: [0u8; 16] };
                let mut min_i64 = i64::MAX;
                let mut max_i64 = i64::MIN;
                let mut all_i64 = true;
                for &(e, v_raw) in chunk {
                    e_vals.push(e);
                    v_vals.push(v_raw);
                    if e < min_e { min_e = e; }
                    if e > max_e { max_e = e; }
                    let val = Val64 { raw: v_raw };
                    let k = val64_to_key16(&self.store.arena, 0, val);
                    if crate::collation::cmp_key16(&k, &min_k) < 0 { min_k = k; }
                    if crate::collation::cmp_key16(&k, &max_k) > 0 { max_k = k; }
                    if all_i64 {
                        if let Some(iv) = extract_i64_from_val(&self.store.arena, val) {
                            if iv < min_i64 { min_i64 = iv; }
                            if iv > max_i64 { max_i64 = iv; }
                        } else {
                            all_i64 = false;
                        }
                    }
                }
                let (bytes, codec_e, codec_v) = encode_columnar_segment(&e_vals, &v_vals);
                let page_id = alloc.alloc_pages(page_span(bytes.len()));
                self.storage.write_pages_contiguous(page_id, &bytes)?;
                new_segs.push(ColumnarSegmentMeta {
                    aid,
                    count: chunk.len() as u32,
                    min_e,
                    max_e,
                    min_k,
                    max_k,
                    min_i64: if all_i64 { min_i64 } else { 0 },
                    max_i64: if all_i64 { max_i64 } else { 0 },
                    has_i64_bounds: all_i64,
                    page_id,
                    byte_len: bytes.len() as u32,
                    raw_bytes: (chunk.len() * 16) as u32,
                    codec_e,
                    codec_v,
                });
            }
        }
        self.manifest.columnar_segments = new_segs;

        // 3. Auto-discover wide groups if >= 90% of entities (>= 256 entities) share an identical
        //    Cardinality::One attribute set of length >= 2.
        let total_entities = by_entity.len();
        if total_entities >= 256 {
            let mut sig_counts: HashMap<Vec<u32>, usize> = HashMap::new();
            for emap in by_entity.values() {
                if emap.len() >= 2 {
                    let mut sig: Vec<u32> = emap
                        .keys()
                        .copied()
                        .filter(|&aid| self.schema.get(aid).cardinality == Cardinality::One)
                        .collect();
                    if sig.len() >= 2 {
                        sig.sort_unstable();
                        *sig_counts.entry(sig).or_insert(0) += 1;
                    }
                }
            }
            if let Some((best_sig, cnt)) = sig_counts.into_iter().max_by_key(|(_, c)| *c) {
                if cnt * 10 >= total_entities * 9 {
                    let already = self.manifest.wide_groups.iter().any(|g| {
                        let mut gs = g.attr_ids.clone();
                        gs.sort_unstable();
                        gs == best_sig
                    });
                    if !already {
                        let gid = self.manifest.wide_groups.len() as u32;
                        self.manifest.wide_groups.push(WideGroupSchema {
                            group_id: gid,
                            name: format!("__auto_wide_{}", gid),
                            attr_ids: best_sig,
                        });
                    }
                }
            }
        }

        if !self.manifest.wide_groups.is_empty() {
            let mut eids: Vec<u64> = by_entity.keys().copied().collect();
            eids.sort_unstable();
            let groups = self.manifest.wide_groups.clone();
            let mut new_chunks = Vec::new();
            for g in &groups {
                if !g.attr_ids.iter().all(|&aid| self.schema.get(aid).cardinality == Cardinality::One) {
                    continue;
                }
                let mut matched_rows: Vec<(u64, Vec<u64>)> = Vec::new();
                for &eid in &eids {
                    if let Some(emap) = by_entity.get(&eid) {
                        if g.attr_ids.iter().all(|aid| emap.contains_key(aid)) {
                            let vals: Vec<u64> = g.attr_ids.iter().map(|aid| emap[aid]).collect();
                            matched_rows.push((eid, vals));
                        }
                    }
                }
                for chunk in matched_rows.chunks(65536) {
                    let n_cols = g.attr_ids.len() + 1;
                    let mut cols: Vec<Vec<u64>> = (0..n_cols).map(|_| Vec::with_capacity(chunk.len())).collect();
                    let mut min_e = u64::MAX;
                    let mut max_e = 0u64;
                    for (eid, vals) in chunk {
                        if *eid < min_e { min_e = *eid; }
                        if *eid > max_e { max_e = *eid; }
                        cols[0].push(*eid);
                        for (ci, &v) in vals.iter().enumerate() {
                            cols[ci + 1].push(v);
                        }
                    }
                    let bytes = encode_wide_chunk(&cols);
                    let page_id = alloc.alloc_pages(page_span(bytes.len()));
                    self.storage.write_pages_contiguous(page_id, &bytes)?;
                    new_chunks.push(WideChunkMeta {
                        group_id: g.group_id,
                        row_count: chunk.len() as u32,
                        min_e,
                        max_e,
                        page_id,
                        byte_len: bytes.len() as u32,
                    });
                }
            }
            self.manifest.wide_chunks = new_chunks;
        }

        self.manifest.columnar_seq = self.live_seq;
        Ok(())
    }

    fn rebuild_sketches_in_memory(&mut self) -> Result<(), SlateError> {
        use crate::sketch::{AttrSketch, EquiDepthHist, HyperLogLog64};
        let mut by_attr: HashMap<u32, (HyperLogLog64, HyperLogLog64, Vec<[u8; 16]>, u64)> =
            HashMap::new();
        let all_eav = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
        for ent in all_eav {
            let k = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
            let slot = by_attr
                .entry(ent.a)
                .or_insert_with(|| (HyperLogLog64::new(), HyperLogLog64::new(), Vec::new(), 0));
            slot.0.observe_u64(ent.e);
            slot.1.observe_bytes(&k.bytes);
            slot.2.push(k.bytes);
            slot.3 += 1;
        }
        let mut new_sketches = std::collections::BTreeMap::new();
        for (aid, (hll_e, hll_v, mut keys, total_rows)) in by_attr {
            keys.sort_unstable();
            let hist_v = EquiDepthHist::build_from_sorted(&keys);
            new_sketches.insert(
                aid,
                AttrSketch {
                    hll_e,
                    hll_v,
                    hist_v,
                    total_rows,
                },
            );
        }
        self.manifest.sketches = new_sketches;
        Ok(())
    }

    /// Build HyperLogLog + EquiDepthHist cardinality sketches for all attributes
    /// and persist them in `Manifest` (`SLSKH1`).
    pub fn build_sketches(&mut self) -> Result<usize, SlateError> {
        self.rebuild_sketches_in_memory()?;
        let min_data = self.superblock.first_data_page();
        let alloc = PageAlloc::new(
            self.superblock.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        let n = self.manifest.sketches.len();
        self.persist_manifest_and_superblock(alloc)?;
        Ok(n)
    }

    pub fn attr_sketch(&self, attr: &str) -> Option<&crate::sketch::AttrSketch> {
        let aid = self.attr_id(attr)?;
        self.manifest.sketches.get(&aid)
    }

    /// Vectorized columnar range scan with Value Zone-Map pruning (`min_i64`/`max_i64`).
    /// Returns `(matching (eid, i64_val) pairs, segments_read, segments_pruned)`.
    pub fn scan_attr_columnar_i64(
        &self,
        attr: &str,
        lo_i64: i64,
        hi_i64: i64,
    ) -> Result<(Vec<(u64, i64)>, usize, usize), SlateError> {
        let aid = self
            .attr_id(attr)
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown attr {attr}")))?;
        let mut out = Vec::new();
        let mut scanned = 0usize;
        let mut pruned = 0usize;
        for seg in &self.manifest.columnar_segments {
            if seg.aid != aid {
                continue;
            }
            if seg.has_i64_bounds && (seg.max_i64 < lo_i64 || seg.min_i64 > hi_i64) {
                pruned += 1;
                continue;
            }
            scanned += 1;
            let bytes = self.storage.read_pages_contiguous(seg.page_id, seg.byte_len as usize)?;
            let (e_col, v_col) = decode_columnar_segment(&bytes)
                .ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;
            for i in 0..e_col.len() {
                if let Some(iv) = extract_i64_from_val(&self.store.arena, Val64 { raw: v_col[i] }) {
                    if iv >= lo_i64 && iv <= hi_i64 {
                        out.push((e_col[i], iv));
                    }
                }
            }
        }
        Ok((out, scanned, pruned))
    }

    pub fn columnar_stats(&self, attr: &str) -> (usize, u64, u64, u64) {
        let Some(aid) = self.attr_id(attr) else {
            return (0, 0, 0, 0);
        };
        let mut segs = 0usize;
        let mut rows = 0u64;
        let mut comp = 0u64;
        let mut raw = 0u64;
        for seg in &self.manifest.columnar_segments {
            if seg.aid == aid {
                segs += 1;
                rows += seg.count as u64;
                comp += seg.byte_len as u64;
                raw += seg.raw_bytes as u64;
            }
        }
        (segs, rows, comp, raw)
    }

    pub fn enable_time_partitioning(&mut self, ts_attr: &str, epoch_width: u64) -> Result<u32, SlateError> {
        let aid = self
            .attr_id(ts_attr)
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown ts attr {ts_attr}")))?;
        self.manifest.ts_attr = Some(aid);
        self.manifest.ts_epoch_width = epoch_width.max(1);
        Ok(aid)
    }

    /// Drops all time-series epochs with `max_ts < cutoff_ts`, pruning non-overlapping
    /// EAV blocks / columnar segments / wide chunks in O(1) metadata + quarantine and
    /// retracting any remaining expired entities cleanly.
    pub fn drop_older_than(&mut self, cutoff_ts: u64) -> Result<usize, SlateError> {
        let Some(ts_aid) = self.manifest.ts_attr else {
            return Ok(0);
        };
        let mut dropped_epochs = Vec::new();
        let mut kept_epochs = Vec::new();
        for ep in std::mem::take(&mut self.manifest.ts_epochs) {
            if ep.max_ts < cutoff_ts {
                if ep.col_page_id > 0 && ep.col_byte_len > 0 {
                    self.manifest
                        .quarantine_extents
                        .push((ep.col_page_id, page_span(ep.col_byte_len as usize)));
                }
                dropped_epochs.push(ep);
            } else {
                kept_epochs.push(ep);
            }
        }
        self.manifest.ts_epochs = kept_epochs;
        if dropped_epochs.is_empty() {
            return Ok(0);
        }

        // Determine non-overlapping [lo_e, hi_e] intervals safe for O(1) block drops
        let mut safe_ranges: Vec<(u64, u64)> = Vec::new();
        for dep in &dropped_epochs {
            let overlaps_kept = self
                .manifest
                .ts_epochs
                .iter()
                .any(|kep| !(dep.max_e < kep.min_e || dep.min_e > kep.max_e));
            if !overlaps_kept {
                safe_ranges.push((dep.min_e, dep.max_e));
            }
        }

        let mut eav_drop_only = true;
        for (_, sc) in &self.schema.schemas {
            if !sc.noindex || sc.is_ref {
                eav_drop_only = false;
                break;
            }
        }

        for &(lo_e, hi_e) in &safe_ranges {
            let mut retained_segs = Vec::with_capacity(self.manifest.columnar_segments.len());
            for seg in std::mem::take(&mut self.manifest.columnar_segments) {
                if seg.min_e >= lo_e && seg.max_e <= hi_e {
                    self.manifest
                        .quarantine_extents
                        .push((seg.page_id, page_span(seg.byte_len as usize)));
                } else {
                    retained_segs.push(seg);
                }
            }
            self.manifest.columnar_segments = retained_segs;

            let mut retained_wc = Vec::with_capacity(self.manifest.wide_chunks.len());
            for wc in std::mem::take(&mut self.manifest.wide_chunks) {
                if wc.min_e >= lo_e && wc.max_e <= hi_e {
                    self.manifest
                        .quarantine_extents
                        .push((wc.page_id, page_span(wc.byte_len as usize)));
                } else {
                    retained_wc.push(wc);
                }
            }
            self.manifest.wide_chunks = retained_wc;

            if eav_drop_only && self.roaring.is_empty() && self.manifest.blobs.is_empty() {
                for p in self.manifest.eav.drop_blocks_strictly_inside(&self.cache, lo_e, hi_e) {
                    self.manifest.quarantine_extents.push((p, 1));
                }
            }
        }

        // Retract any remaining live entities whose timestamp < cutoff_ts
        let mut expired_eids: HashSet<u64> = HashSet::new();
        let mut to_retract: Vec<EavEntry> = Vec::new();
        for dep in &dropped_epochs {
            let ents = self.manifest.eav.scan_range(
                dep.min_e,
                0,
                0,
                dep.max_e,
                u32::MAX,
                u64::MAX,
                &self.storage,
                &self.cache,
            )?;
            let mut by_e: HashMap<u64, Vec<EavEntry>> = HashMap::new();
            for ent in ents {
                by_e.entry(ent.e).or_default().push(ent);
            }
            for (eid, rows) in by_e {
                let is_expired = rows.iter().any(|r| {
                    r.a == ts_aid
                        && extract_ts_u64(&self.store.arena, Val64 { raw: r.v })
                            .map_or(false, |ts| ts < cutoff_ts)
                });
                if is_expired {
                    expired_eids.insert(eid);
                    to_retract.extend(rows);
                }
            }
        }
        let mut total_dropped_entities = expired_eids.len();

        if !to_retract.is_empty() {
            let mut eav_r = Vec::with_capacity(to_retract.len());
            let mut ave_r = Vec::with_capacity(to_retract.len());
            let mut vae_r = Vec::new();
            for ent in to_retract {
                eav_r.push(EavEntry { e: ent.e, a: ent.a, v: ent.v, op: OP_RETRACT });
                let sc = self.schema.get(ent.a);
                if !sc.noindex {
                    let k = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
                    ave_r.push(AveEntry { a: ent.a, key16: k, e: ent.e, v: ent.v, op: OP_RETRACT });
                }
                if sc.is_ref {
                    if let Some(vr) = self.decode_eid_val(Val64 { raw: ent.v }) {
                        vae_r.push(VaeEntry { v_ref: vr, a: ent.a, e: ent.e, op: OP_RETRACT });
                    }
                }
            }
            self.stage_entries(eav_r, ave_r, vae_r);
        }

        if total_dropped_entities == 0 {
            total_dropped_entities = dropped_epochs.iter().map(|ep| ep.row_count as usize).sum();
        }
        self.flush_and_commit()?;
        Ok(total_dropped_entities)
    }

    pub fn define_wide_group(&mut self, name: &str, attrs: &[&str]) -> Result<u32, SlateError> {
        let mut aids = Vec::with_capacity(attrs.len());
        for a in attrs {
            let aid = self
                .attr_id(a)
                .ok_or_else(|| SlateError::InvalidQuery(format!("unknown wide attr {a}")))?;
            aids.push(aid);
        }
        if let Some(existing) = self.manifest.wide_groups.iter().find(|g| g.name == name) {
            return Ok(existing.group_id);
        }
        let mut sorted_new = aids.clone();
        sorted_new.sort_unstable();
        if let Some(auto_g) = self.manifest.wide_groups.iter_mut().find(|g| {
            if !g.name.starts_with("__auto_wide_") {
                return false;
            }
            let mut gs = g.attr_ids.clone();
            gs.sort_unstable();
            gs == sorted_new
        }) {
            auto_g.name = name.to_string();
            auto_g.attr_ids = aids;
            return Ok(auto_g.group_id);
        }
        let gid = self.manifest.wide_groups.len() as u32;
        self.manifest.wide_groups.push(WideGroupSchema {
            group_id: gid,
            name: name.to_string(),
            attr_ids: aids,
        });
        Ok(gid)
    }

    pub fn compact_wide_groups(&mut self) -> Result<usize, SlateError> {
        self.flush_and_commit()?;
        if self.manifest.wide_groups.is_empty() {
            return Ok(0);
        }
        let min_data = self.superblock.first_data_page();
        let mut alloc = PageAlloc::new(
            self.superblock.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        for old_wc in std::mem::take(&mut self.manifest.wide_chunks) {
            self.manifest
                .quarantine_extents
                .push((old_wc.page_id, page_span(old_wc.byte_len as usize)));
        }

        let live = self.manifest.eav.scan_all_live(&self.storage, &self.cache)?;
        let mut by_e: HashMap<u64, HashMap<u32, u64>> = HashMap::new();
        for ent in live {
            by_e.entry(ent.e).or_default().insert(ent.a, ent.v);
        }
        let mut eids: Vec<u64> = by_e.keys().copied().collect();
        eids.sort_unstable();

        let groups = self.manifest.wide_groups.clone();
        let mut new_chunks = Vec::new();
        for g in &groups {
            let mut matched_rows: Vec<(u64, Vec<u64>)> = Vec::new();
            for &eid in &eids {
                if let Some(emap) = by_e.get(&eid) {
                    if g.attr_ids.iter().all(|aid| emap.contains_key(aid)) {
                        let vals: Vec<u64> = g.attr_ids.iter().map(|aid| emap[aid]).collect();
                        matched_rows.push((eid, vals));
                    }
                }
            }
            for chunk in matched_rows.chunks(65536) {
                let n_cols = g.attr_ids.len() + 1;
                let mut cols: Vec<Vec<u64>> = (0..n_cols).map(|_| Vec::with_capacity(chunk.len())).collect();
                let mut min_e = u64::MAX;
                let mut max_e = 0u64;
                for (eid, vals) in chunk {
                    if *eid < min_e { min_e = *eid; }
                    if *eid > max_e { max_e = *eid; }
                    cols[0].push(*eid);
                    for (ci, &v) in vals.iter().enumerate() {
                        cols[ci + 1].push(v);
                    }
                }
                let bytes = encode_wide_chunk(&cols);
                let page_id = alloc.alloc_pages(page_span(bytes.len()));
                self.storage.write_pages_contiguous(page_id, &bytes)?;
                new_chunks.push(WideChunkMeta {
                    group_id: g.group_id,
                    row_count: chunk.len() as u32,
                    min_e,
                    max_e,
                    page_id,
                    byte_len: bytes.len() as u32,
                });
            }
        }
        let cnt = new_chunks.len();
        self.manifest.wide_chunks = new_chunks;
        self.manifest.columnar_seq = self.live_seq;
        self.persist_manifest_and_superblock(alloc)?;
        Ok(cnt)
    }

    pub fn scan_wide_group(&self, name: &str) -> Result<Vec<(u64, Vec<u64>)>, SlateError> {
        let g = self
            .manifest
            .wide_groups
            .iter()
            .find(|g| g.name == name)
            .ok_or_else(|| SlateError::InvalidQuery(format!("unknown wide group {name}")))?;
        let n_cols = g.attr_ids.len() + 1;
        let mut out = Vec::new();
        for wc in &self.manifest.wide_chunks {
            if wc.group_id != g.group_id {
                continue;
            }
            let bytes = self.storage.read_pages_contiguous(wc.page_id, wc.byte_len as usize)?;
            let cols = decode_wide_chunk(&bytes, n_cols)
                .ok_or(SlateError::Storage(StorageError::ChecksumMismatch))?;
            let nrows = cols[0].len();
            for r in 0..nrows {
                let eid = cols[0][r];
                let mut vals = Vec::with_capacity(g.attr_ids.len());
                for c in 1..n_cols {
                    vals.push(cols[c][r]);
                }
                out.push((eid, vals));
            }
        }
        Ok(out)
    }

    fn persist_manifest_and_superblock(&mut self, mut alloc: PageAlloc) -> Result<(), SlateError> {
        let min_data = self.superblock.first_data_page();
        if self.superblock.manifest_page >= min_data && self.superblock.manifest_len > 0 {
            self.manifest
                .quarantine_extents
                .push((self.superblock.manifest_page, page_span(self.superblock.manifest_len as usize)));
        }
        coalesce_extents(&mut alloc.free_extents, min_data);
        self.manifest.free_extents = alloc.free_extents;
        let m_bytes = self.manifest.encode_bytes();
        let mut alloc2 = PageAlloc::new(
            alloc.next_page,
            min_data,
            std::mem::take(&mut self.manifest.free_extents),
        );
        let m_page = alloc2.alloc_pages(page_span(m_bytes.len()));
        self.manifest.free_extents = alloc2.free_extents;
        self.storage.write_pages_contiguous(m_page, &m_bytes)?;
        self.storage.sync()?;

        let old_sb_bytes = encode_superblock(&self.superblock);
        let prev_commit_hash = blake3_hash(&old_sb_bytes);
        let root_merkle =
            compute_root_merkle(&m_bytes, &self.store, &self.schema, self.superblock.next_eid);
        self.superblock.seq = self.live_seq;
        self.superblock.next_page = alloc2.next_page;
        self.superblock.manifest_page = m_page;
        self.superblock.manifest_len = m_bytes.len() as u32;
        self.superblock.prev_commit_hash = prev_commit_hash;
        self.superblock.root_merkle = root_merkle;
        let sb_page = encode_superblock(&self.superblock);
        self.storage.write_page(self.superblock.slot_page(), &sb_page)?;
        self.storage.sync()?;
        Ok(())
    }

    /// Helper for `tx.rs` to apply staged EAV/AVE/VAE entries directly into memtables.
    pub(crate) fn stage_entries(
        &mut self,
        eav: Vec<EavEntry>,
        ave: Vec<AveEntry>,
        vae: Vec<VaeEntry>,
    ) {
        if !self.roaring.is_empty() {
            let roaring = Arc::make_mut(&mut self.roaring);
            for ent in &eav {
                if roaring.attrs.contains_key(&ent.a) {
                    let v = Val64 { raw: ent.v };
                    let k = val64_to_key16(&self.store.arena, 0, v);
                    let exact = is_key16_exact(&self.store.arena, v);
                    roaring.apply_delta(ent.e, ent.a, k.bytes, exact, ent.op);
                }
            }
        }
        if let Some(ts_aid) = self.manifest.ts_attr {
            let ew = self.manifest.ts_epoch_width.max(1);
            for ent in &eav {
                if ent.a == ts_aid && ent.op == OP_ASSERT {
                    if let Some(ts) = extract_ts_u64(&self.store.arena, Val64 { raw: ent.v }) {
                        let epoch_id = ts / ew;
                        match self.manifest.ts_epochs.binary_search_by_key(&epoch_id, |ep| ep.epoch_id) {
                            Ok(idx) => {
                                let ep = &mut self.manifest.ts_epochs[idx];
                                if ts < ep.min_ts { ep.min_ts = ts; }
                                if ts > ep.max_ts { ep.max_ts = ts; }
                                if ent.e < ep.min_e { ep.min_e = ent.e; }
                                if ent.e > ep.max_e { ep.max_e = ent.e; }
                                ep.row_count += 1;
                            }
                            Err(idx) => {
                                self.manifest.ts_epochs.insert(
                                    idx,
                                    TimeEpochMeta {
                                        epoch_id,
                                        min_ts: ts,
                                        max_ts: ts,
                                        min_e: ent.e,
                                        max_e: ent.e,
                                        row_count: 1,
                                        col_page_id: 0,
                                        col_byte_len: 0,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
        if !self.manifest.sketches.is_empty() {
            for ent in &eav {
                if ent.op == OP_ASSERT {
                    if let Some(sk) = self.manifest.sketches.get_mut(&ent.a) {
                        let k = val64_to_key16(&self.store.arena, 0, Val64 { raw: ent.v });
                        sk.hll_e.observe_u64(ent.e);
                        sk.hll_v.observe_bytes(&k.bytes);
                        sk.total_rows = sk.total_rows.saturating_add(1);
                    }
                }
            }
        }
        for ent in &ave {
            if ent.key16.bytes[15] >= 15
                && (ent.key16.bytes[0] == RANK_STR || ent.key16.bytes[0] == RANK_BIN)
            {
                if let Some(bytes) = strata::canon_key::read_str_or_bin_bytes(
                    &self.store.arena,
                    0,
                    Val64 { raw: ent.v },
                ) {
                    if ent.op == OP_ASSERT {
                        self.manifest.long_keys.insert(ent.a, ent.key16.bytes[0], bytes, ent.e, ent.v);
                    } else if ent.op == OP_RETRACT {
                        self.manifest.long_keys.remove(ent.a, ent.key16.bytes[0], &bytes, ent.e);
                    }
                }
            }
        }
        for ent in &eav {
            if ent.op == OP_RETRACT {
                let v = Val64 { raw: ent.v };
                if val_tag(v) == ValTag::Ref44 && decode_ref44(v).0 == KIND_EXT {
                    if let Some(bref) = read_blob_ref_from_arena(&self.store.arena, 0, v) {
                        self.manifest.blobs.dec_ref(&bref.root_hash, false);
                    }
                }
            }
        }
        self.manifest.eav.apply_batch(eav);
        self.manifest.ave.apply_batch(ave);
        self.manifest.vae.apply_batch(vae);
    }

    // ========================================================================
    // M6.1 & M6.2: Out-of-Line CAS Blob Extent Store & Long-Key Prefix Index
    // ========================================================================

    /// Stream an arbitrary `Read` source directly into 256 KiB BLAKE3-verified CAS chunks
    /// on `storage` (bypassing `StrataArena` and `BlockCache`) and return a compact `BlobRef`.
    pub fn put_blob_stream<R: std::io::Read>(
        &mut self,
        reader: &mut R,
        is_str: bool,
    ) -> Result<BlobRef, SlateError> {
        let min_data = self.superblock.first_data_page();
        let mut alloc = PageAlloc::new(self.superblock.next_page, min_data, Vec::new());
        let bref = self
            .manifest
            .blobs
            .put_stream(reader, is_str, &mut alloc, &mut self.storage)?;
        self.superblock.next_page = alloc.next_page;
        if let Some(entry) = self.manifest.blobs.blobs.get(&bref.root_hash) {
            self.pending_wal_blobs.push(entry.clone());
        }
        Ok(bref)
    }

    /// Stream a multi-MB payload directly into `storage` and commit the single 80-byte
    /// `BlobRef` datom for `(eid, attr)` cleanly in the WAL/Manifest.
    pub fn put_blob_datom<R: std::io::Read>(
        &mut self,
        eid: u64,
        attr: &str,
        reader: &mut R,
        is_str: bool,
    ) -> Result<crate::tx::TxReport, SlateError> {
        let aid = ensure_attr_id(&mut self.store, attr)?;
        let sc = self.schema.get(aid);
        let bref = self.put_blob_stream(reader, is_str)?;
        let db_val = alloc_blob_ref_in_store(&mut self.store, &bref).ok_or(SlateError::ArenaFull)?;
        let k16 = val64_to_key16(&self.store.arena, 0, db_val);

        let mut eav_batch = Vec::new();
        let mut ave_batch = Vec::new();
        let mut retracted = 0usize;
        if sc.cardinality == crate::schema::Cardinality::One {
            let existing = self.scan_eav(eid, Some(aid))?;
            for old in existing {
                let pk16 = val64_to_key16(&self.store.arena, 0, Val64 { raw: old.v });
                eav_batch.push(EavEntry { e: eid, a: aid, v: old.v, op: OP_RETRACT });
                if !sc.noindex {
                    ave_batch.push(AveEntry { a: aid, key16: pk16, e: eid, v: old.v, op: OP_RETRACT });
                }
                retracted += 1;
            }
        }
        eav_batch.push(EavEntry { e: eid, a: aid, v: db_val.raw, op: OP_ASSERT });
        if !sc.noindex {
            ave_batch.push(AveEntry { a: aid, key16: k16, e: eid, v: db_val.raw, op: OP_ASSERT });
        }
        let wal_eav = eav_batch.clone();
        self.stage_entries(eav_batch, ave_batch, Vec::new());
        self.commit_wal_or_checkpoint(&wal_eav)?;
        Ok(crate::tx::TxReport {
            tempids: HashMap::new(),
            datoms_asserted: 1,
            datoms_retracted: retracted,
            commit_seq: self.live_seq,
            scrubbed: false,
        })
    }

    /// Byte-range read of a `BlobRef` (or inline/arena string/bin) attribute for `(eid, attr)`,
    /// fetching and BLAKE3-verifying ONLY overlapping 256 KiB chunks directly from `storage`.
    pub fn get_blob_range(
        &self,
        eid: u64,
        attr: &str,
        offset: u64,
        len: usize,
    ) -> Result<Vec<u8>, SlateError> {
        let Some(aid) = self.attr_id(attr) else {
            return Ok(Vec::new());
        };
        let ents = self.scan_eav(eid, Some(aid))?;
        let Some(ent) = ents.first() else {
            return Ok(Vec::new());
        };
        let v = Val64 { raw: ent.v };
        if let Some(bref) = read_blob_ref_from_arena(&self.store.arena, 0, v) {
            return Ok(self
                .manifest
                .blobs
                .read_range(&self.storage, &bref.root_hash, offset, len)?);
        }
        if let Some(bytes) = strata::canon_key::read_str_or_bin_bytes(&self.store.arena, 0, v) {
            let off_us = offset as usize;
            if off_us >= bytes.len() || len == 0 {
                return Ok(Vec::new());
            }
            let end = off_us.saturating_add(len).min(bytes.len());
            return Ok(bytes[off_us..end].to_vec());
        }
        Ok(Vec::new())
    }

    /// Read full bytes of a `Val64` if it is an out-of-line `BlobRef`.
    pub fn read_blob_val(&self, val: Val64) -> Result<Option<(bool, Vec<u8>)>, SlateError> {
        if let Some(bref) = read_blob_ref_from_arena(&self.store.arena, 0, val) {
            let bytes = self.manifest.blobs.read_all(&self.storage, &bref.root_hash)?;
            return Ok(Some((bref.is_str, bytes)));
        }
        Ok(None)
    }

    /// Encode UTF-8 string bytes into the DB, automatically tiering payloads `> 4096` bytes
    /// into the out-of-line CAS Blob Store.
    pub(crate) fn encode_str_bytes_tiering(&mut self, bytes: &[u8]) -> Result<Val64, SlateError> {
        if bytes.len() > BLOB_INLINE_THRESHOLD {
            let mut cursor = std::io::Cursor::new(bytes);
            let bref = self.put_blob_stream(&mut cursor, true)?;
            return alloc_blob_ref_in_store(&mut self.store, &bref).ok_or(SlateError::ArenaFull);
        }
        encode_str_bytes_to_db(&mut self.store, bytes)
    }

    /// Encode raw binary bytes into the DB, automatically tiering payloads `> 4096` bytes
    /// into the out-of-line CAS Blob Store.
    pub(crate) fn encode_bin_bytes_tiering(&mut self, bytes: &[u8]) -> Result<Val64, SlateError> {
        if bytes.len() > BLOB_INLINE_THRESHOLD {
            let mut cursor = std::io::Cursor::new(bytes);
            let bref = self.put_blob_stream(&mut cursor, false)?;
            return alloc_blob_ref_in_store(&mut self.store, &bref).ok_or(SlateError::ArenaFull);
        }
        encode_bin_bytes_to_db(&mut self.store, bytes)
    }

    /// Exact `O(log N + K)` lexicographical prefix listing for indexed string attributes.
    /// Routes `prefix.len() >= 15` through `LongKeyIndex` (`SLLPK1`) to eliminate 14-byte
    /// `CollationKey16` prefix collisions over deep paths/URLs.
    pub fn list_prefix(
        &self,
        attr: &str,
        prefix: &str,
        limit: usize,
    ) -> Result<Vec<(u64, String)>, SlateError> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        let Some(aid) = self.attr_id(attr) else {
            return Ok(Vec::new());
        };
        let pbytes = prefix.as_bytes();
        if pbytes.len() >= LONG_KEY_MIN_LEN {
            let hits = self
                .manifest
                .long_keys
                .scan_prefix(aid, RANK_STR, pbytes, limit);
            let mut out = Vec::with_capacity(hits.len());
            for (eid, _vraw, full_bytes) in hits {
                if let Ok(s) = String::from_utf8(full_bytes) {
                    out.push((eid, s));
                }
            }
            return Ok(out);
        }

        let lo_k = crate::collation::encode_bytes_key16(RANK_STR, pbytes);
        let mut hi_k = crate::collation::CollationKey16 { bytes: [0xFFu8; 16] };
        hi_k.bytes[0] = RANK_STR;
        let copy_len = pbytes.len().min(14);
        if copy_len > 0 {
            hi_k.bytes[1..1 + copy_len].copy_from_slice(&pbytes[..copy_len]);
        }
        let entries = self.scan_ave_range(aid, &lo_k, &hi_k)?;
        let mut matched: Vec<(String, u64)> = Vec::new();
        for ent in entries {
            let v = Val64 { raw: ent.v };
            if let Some(sbytes) = strata::canon_key::read_str_or_bin_bytes(&self.store.arena, 0, v) {
                if sbytes.starts_with(pbytes) {
                    if let Ok(s) = String::from_utf8(sbytes) {
                        matched.push((s, ent.e));
                    }
                }
            } else if let Some((true, bbytes)) = self.read_blob_val(v)? {
                if bbytes.starts_with(pbytes) {
                    if let Ok(s) = String::from_utf8(bbytes) {
                        matched.push((s, ent.e));
                    }
                }
            }
        }
        matched.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        matched.truncate(limit);
        Ok(matched.into_iter().map(|(s, e)| (e, s)).collect())
    }
}

fn is_key16_exact(arena: &strata::arena::Arena, v: Val64) -> bool {
    match val_tag(v) {
        ValTag::Nil
        | ValTag::Bool
        | ValTag::I48
        | ValTag::F64
        | ValTag::InlineStr
        | ValTag::InlineBin
        | ValTag::EmptyVec
        | ValTag::EmptyMap => true,
        ValTag::Ref44 => {
            let (k, rel) = decode_ref44(v);
            match k {
                strata::val64::KIND_I64 | strata::val64::KIND_U64 => true,
                strata::val64::KIND_STR | strata::val64::KIND_BIN => {
                    if let Some(addr) = resolve_rel_addr(0, rel, arena.len(), false) {
                        header_len(arena.read_word(addr)) <= 14
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn extract_i64_from_val(arena: &strata::arena::Arena, v: Val64) -> Option<i64> {
    match val_tag(v) {
        ValTag::I48 => Some(decode_i48(v)),
        ValTag::Ref44 => {
            let (k, rel) = decode_ref44(v);
            let addr = resolve_rel_addr(0, rel, arena.len(), false)?;
            match k {
                strata::val64::KIND_I64 => Some(arena.read_word(addr + 1) as i64),
                strata::val64::KIND_U64 => i64::try_from(arena.read_word(addr + 1)).ok(),
                _ => None,
            }
        }
        _ => None,
    }
}

fn extract_ts_u64(arena: &strata::arena::Arena, v: Val64) -> Option<u64> {
    match val_tag(v) {
        ValTag::I48 => {
            let iv = decode_i48(v);
            if iv >= 0 { Some(iv as u64) } else { None }
        }
        ValTag::Ref44 => {
            let (k, rel) = decode_ref44(v);
            let addr = resolve_rel_addr(0, rel, arena.len(), false)?;
            match k {
                strata::val64::KIND_U64 => Some(arena.read_word(addr + 1)),
                strata::val64::KIND_I64 => {
                    let iv = arena.read_word(addr + 1) as i64;
                    if iv >= 0 { Some(iv as u64) } else { None }
                }
                _ => None,
            }
        }
        _ => None,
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
