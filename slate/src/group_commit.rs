use std::collections::HashMap;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;

use strata::hash::blake3_hash;
use strata::strata::{StrataRef, StrataStore};

use crate::arena_log::{encode_arena_chunk, encode_sym_schema};
use crate::block::{AveEntry, EavEntry, PAGE_SIZE, VaeEntry};
use crate::db::{SlateDb, SlateError, SlateSnapshot, compute_root_merkle_parts, page_span};
use crate::lsm::{
    ArenaChunkMeta, AveBlockMeta, BlockCache, EavBlockMeta, MemTable, PageAlloc, VaeBlockMeta,
    coalesce_extents,
};
use crate::query::PreparedQuery;
use crate::query_ast::{Bind, Query};
use crate::schema::AttrSchema;
use crate::storage::{
    Storage, Superblock, WAL_HEADER_SIZE, encode_superblock, wal_half_bounds,
};
use crate::tx::{AttrHandle, TxBuilder, TxReport, TypedTxBatch};
use crate::wal::{WalDeltaRef, write_wal_delta_with_scratch};

enum PendingKind {
    Builder(TxBuilder),
    Typed(TypedTxBatch),
}

struct PendingTx {
    ticket: u64,
    kind: PendingKind,
}

struct QueueState {
    leader_active: bool,
    next_ticket: u64,
    pending: Vec<PendingTx>,
    results: HashMap<u64, Result<TxReport, SlateError>>,
}

struct BgCheckpointJob {
    // Frozen memtables shared read-only with foreground `flushing`.
    frozen_eav: Arc<MemTable<EavEntry>>,
    frozen_ave: Arc<MemTable<AveEntry>>,
    frozen_vae: Arc<MemTable<VaeEntry>>,
    // Cloned disk metadata at snapshot time.
    eav_l0: Vec<Vec<EavBlockMeta>>,
    eav_l1: Vec<EavBlockMeta>,
    eav_l2: Vec<EavBlockMeta>,
    ave_l0: Vec<Vec<AveBlockMeta>>,
    ave_l1: Vec<AveBlockMeta>,
    ave_l2: Vec<AveBlockMeta>,
    vae_l0: Vec<Vec<VaeBlockMeta>>,
    vae_l1: Vec<VaeBlockMeta>,
    vae_l2: Vec<VaeBlockMeta>,
    free_extents: Vec<(u64, u64)>,
    quarantine_extents: Vec<(u64, u64)>,
    arena_chunks: Vec<ArenaChunkMeta>,
    columnar_segments: Vec<crate::lsm::ColumnarSegmentMeta>,
    ts_attr: Option<u32>,
    ts_epoch_width: u64,
    ts_epochs: Vec<crate::lsm::TimeEpochMeta>,
    wide_groups: Vec<crate::lsm::WideGroupSchema>,
    wide_chunks: Vec<crate::lsm::WideChunkMeta>,
    sketches: std::collections::BTreeMap<u32, crate::sketch::AttrSketch>,
    blobs: crate::blob::BlobCatalog,
    long_keys: crate::long_key::LongKeyIndex,
    auto_demoted_ave: std::collections::BTreeSet<u32>,
    columnar_seq: u64,
    ave_bloom_attrs: std::collections::HashSet<u32>,
    ckpt_arena_watermark: usize,
    snap_arena_end: usize,
    new_arena_words: Vec<u64>,
    sym_schema_bytes: Vec<u8>,
    sc_bytes: Vec<u8>,
    old_sb: Superblock,
    snap_live_seq: u64,
    snap_next_eid: u64,
}

struct BgCheckpointResult {
    eav_l0: Vec<Vec<EavBlockMeta>>,
    eav_l1: Vec<EavBlockMeta>,
    eav_l2: Vec<EavBlockMeta>,
    ave_l0: Vec<Vec<AveBlockMeta>>,
    ave_l1: Vec<AveBlockMeta>,
    ave_l2: Vec<AveBlockMeta>,
    vae_l0: Vec<Vec<VaeBlockMeta>>,
    vae_l1: Vec<VaeBlockMeta>,
    vae_l2: Vec<VaeBlockMeta>,
    free_extents: Vec<(u64, u64)>,
    quarantine_extents: Vec<(u64, u64)>,
    arena_chunks: Vec<ArenaChunkMeta>,
    dead_pages: Vec<u64>,
    snap_arena_end: usize,
    new_seq: u64,
    new_next_page: u64,
    manifest_page: u64,
    manifest_len: u32,
    arena_page: u64,
    arena_len: u32,
    prev_commit_hash: [u8; 32],
    root_merkle: [u8; 32],
}

struct BgState {
    job: Option<BgCheckpointJob>,
    completed: Option<Result<BgCheckpointResult, SlateError>>,
    in_flight: bool,
    shutdown: bool,
}

/// Thread-safe, group-committing wrapper around `SlateDb<S>` with:
/// - Leader-follower group commit batching concurrent `transact()` callers into 1 WAL frame + 1 `sync()`.
/// - Asynchronous background checkpointing over ping-pong WAL halves when `Storage::clone_shared_handle()` is supported.
pub struct GroupCommitDb<S: Storage + Send + 'static> {
    db: Mutex<SlateDb<S>>,
    queue: Mutex<QueueState>,
    queue_cv: Condvar,
    bg_state: Arc<Mutex<BgState>>,
    bg_cv: Arc<Condvar>,
    has_bg_worker: bool,
    bg_thread: Option<JoinHandle<()>>,
}

struct LeaderGuard<'a, S: Storage + Send + 'static> {
    owner: &'a GroupCommitDb<S>,
    active: bool,
}

impl<'a, S: Storage + Send + 'static> Drop for LeaderGuard<'a, S> {
    fn drop(&mut self) {
        if self.active {
            let mut q = self.owner.queue.lock().unwrap();
            q.leader_active = false;
            self.owner.queue_cv.notify_all();
        }
    }
}

fn run_bg_checkpoint_job(
    job: BgCheckpointJob,
    storage: &mut dyn Storage,
) -> Result<BgCheckpointResult, SlateError> {
    let min_data = job.old_sb.first_data_page();
    let mut cache = BlockCache::new();
    let mut alloc = PageAlloc::new(job.old_sb.next_page, min_data, job.free_extents);
    let old_quarantine = job.quarantine_extents;

    let mut manifest = crate::lsm::Manifest::default();
    manifest.eav.l0 = job.eav_l0;
    manifest.eav.l1 = job.eav_l1;
    manifest.eav.l2 = job.eav_l2;
    manifest.ave.l0 = job.ave_l0;
    manifest.ave.l1 = job.ave_l1;
    manifest.ave.l2 = job.ave_l2;
    manifest.vae.l0 = job.vae_l0;
    manifest.vae.l1 = job.vae_l1;
    manifest.vae.l2 = job.vae_l2;
    manifest.arena_chunks = job.arena_chunks;
    manifest.columnar_segments = job.columnar_segments;
    manifest.ts_attr = job.ts_attr;
    manifest.ts_epoch_width = job.ts_epoch_width;
    manifest.ts_epochs = job.ts_epochs;
    manifest.wide_groups = job.wide_groups;
    manifest.wide_chunks = job.wide_chunks;
    manifest.sketches = job.sketches;
    manifest.blobs = job.blobs;
    manifest.long_keys = job.long_keys;
    manifest.auto_demoted_ave = job.auto_demoted_ave;
    manifest.columnar_seq = job.columnar_seq;

    manifest
        .eav
        .flush_mem_table_to_l0(&job.frozen_eav, &mut alloc, storage, &mut cache)?;
    manifest
        .ave
        .flush_mem_table_to_l0(&job.frozen_ave, &mut alloc, storage, &mut cache)?;
    manifest
        .vae
        .flush_mem_table_to_l0(&job.frozen_vae, &mut alloc, storage, &mut cache)?;

    let mut dead_pages = Vec::new();
    dead_pages.extend(manifest.eav.maybe_compact(&mut alloc, storage, &mut cache, false)?);
    dead_pages.extend(manifest.ave.maybe_compact_selective(
        &mut alloc,
        storage,
        &mut cache,
        false,
        Some(&job.ave_bloom_attrs),
    )?);
    dead_pages.extend(manifest.vae.maybe_compact(&mut alloc, storage, &mut cache, false)?);

    if !job.new_arena_words.is_empty() {
        let c_bytes = encode_arena_chunk(job.ckpt_arena_watermark as u64, &job.new_arena_words);
        let c_page = alloc.alloc_pages(page_span(c_bytes.len()));
        storage.write_pages_contiguous(c_page, &c_bytes)?;
        manifest.arena_chunks.push(ArenaChunkMeta {
            page_id: c_page,
            byte_len: c_bytes.len() as u32,
            word_start: job.ckpt_arena_watermark as u64,
            word_count: job.new_arena_words.len() as u64,
        });
    }

    let ss_page = alloc.alloc_pages(page_span(job.sym_schema_bytes.len()));
    storage.write_pages_contiguous(ss_page, &job.sym_schema_bytes)?;

    let mut new_quarantine: Vec<(u64, u64)> = Vec::new();
    for &p in &dead_pages {
        new_quarantine.push((p, 1));
    }
    if job.old_sb.manifest_page >= min_data && job.old_sb.manifest_len > 0 {
        new_quarantine.push((
            job.old_sb.manifest_page,
            page_span(job.old_sb.manifest_len as usize),
        ));
    }
    if job.old_sb.arena_page >= min_data && job.old_sb.arena_len > 0 {
        new_quarantine.push((
            job.old_sb.arena_page,
            page_span(job.old_sb.arena_len as usize),
        ));
    }
    coalesce_extents(&mut new_quarantine, min_data);

    manifest.free_extents = alloc.free_extents.clone();
    manifest.free_extents.extend_from_slice(&old_quarantine);
    coalesce_extents(&mut manifest.free_extents, min_data);
    manifest.quarantine_extents = new_quarantine;
    let est_bytes = manifest.encode_bytes();
    let est_pages = page_span(est_bytes.len() + 64);
    let mut m_page = alloc.alloc_pages(est_pages);

    manifest.free_extents = alloc.free_extents;
    manifest.free_extents.extend_from_slice(&old_quarantine);
    coalesce_extents(&mut manifest.free_extents, min_data);
    let m_bytes = manifest.encode_bytes();
    if page_span(m_bytes.len()) > est_pages {
        m_page = alloc.next_page.max(min_data);
        alloc.next_page = m_page + page_span(m_bytes.len());
    }
    storage.write_pages_contiguous(m_page, &m_bytes)?;
    storage.sync()?;

    let old_sb_bytes = encode_superblock(&job.old_sb);
    let prev_commit_hash = blake3_hash(&old_sb_bytes);
    let root_merkle =
        compute_root_merkle_parts(&m_bytes, &job.sc_bytes, job.snap_next_eid, job.snap_arena_end);

    let mut new_sb = job.old_sb;
    new_sb.seq = job.snap_live_seq;
    new_sb.wal_epoch += 1;
    new_sb.next_page = alloc.next_page;
    new_sb.manifest_page = m_page;
    new_sb.manifest_len = m_bytes.len() as u32;
    new_sb.arena_page = ss_page;
    new_sb.arena_len = job.sym_schema_bytes.len() as u32;
    new_sb.prev_commit_hash = prev_commit_hash;
    new_sb.root_merkle = root_merkle;

    let sb_page = encode_superblock(&new_sb);
    storage.write_page(new_sb.slot_page(), &sb_page)?;
    storage.sync()?;

    Ok(BgCheckpointResult {
        eav_l0: manifest.eav.l0,
        eav_l1: manifest.eav.l1,
        eav_l2: manifest.eav.l2,
        ave_l0: manifest.ave.l0,
        ave_l1: manifest.ave.l1,
        ave_l2: manifest.ave.l2,
        vae_l0: manifest.vae.l0,
        vae_l1: manifest.vae.l1,
        vae_l2: manifest.vae.l2,
        free_extents: manifest.free_extents,
        quarantine_extents: manifest.quarantine_extents,
        arena_chunks: manifest.arena_chunks,
        dead_pages,
        snap_arena_end: job.snap_arena_end,
        new_seq: new_sb.seq,
        new_next_page: new_sb.next_page,
        manifest_page: new_sb.manifest_page,
        manifest_len: new_sb.manifest_len,
        arena_page: new_sb.arena_page,
        arena_len: new_sb.arena_len,
        prev_commit_hash,
        root_merkle,
    })
}

impl<S: Storage + Send + 'static> GroupCommitDb<S> {
    pub fn new(db: SlateDb<S>) -> Self {
        let bg_storage = db.storage.clone_shared_handle();
        let bg_state = Arc::new(Mutex::new(BgState {
            job: None,
            completed: None,
            in_flight: false,
            shutdown: false,
        }));
        let bg_cv = Arc::new(Condvar::new());
        let has_bg_worker = bg_storage.is_some();

        let bg_thread = bg_storage.map(|mut st| {
            let st_ref = Arc::clone(&bg_state);
            let cv_ref = Arc::clone(&bg_cv);
            std::thread::Builder::new()
                .name("slate-bg-ckpt".to_string())
                .spawn(move || {
                    loop {
                        let job = {
                            let mut g = st_ref.lock().unwrap();
                            while g.job.is_none() && !g.shutdown {
                                g = cv_ref.wait(g).unwrap();
                            }
                            if g.shutdown && g.job.is_none() {
                                break;
                            }
                            g.job.take().unwrap()
                        };
                        let res = run_bg_checkpoint_job(job, &mut st);
                        let mut g = st_ref.lock().unwrap();
                        g.completed = Some(res);
                        g.in_flight = false;
                        cv_ref.notify_all();
                    }
                })
                .expect("spawn slate-bg-ckpt")
        });

        Self {
            db: Mutex::new(db),
            queue: Mutex::new(QueueState {
                leader_active: false,
                next_ticket: 1,
                pending: Vec::new(),
                results: HashMap::new(),
            }),
            queue_cv: Condvar::new(),
            bg_state,
            bg_cv,
            has_bg_worker,
            bg_thread,
        }
    }

    fn install_completed_if_any(&self, db: &mut SlateDb<S>) -> Result<(), SlateError> {
        let comp = {
            let mut g = self.bg_state.lock().unwrap();
            g.completed.take()
        };
        if let Some(res) = comp {
            let r = res?;
            db.manifest.eav.l0 = r.eav_l0;
            db.manifest.eav.l1 = r.eav_l1;
            db.manifest.eav.l2 = r.eav_l2;
            db.manifest.eav.flushing = None;
            db.manifest.ave.l0 = r.ave_l0;
            db.manifest.ave.l1 = r.ave_l1;
            db.manifest.ave.l2 = r.ave_l2;
            db.manifest.ave.flushing = None;
            db.manifest.vae.l0 = r.vae_l0;
            db.manifest.vae.l1 = r.vae_l1;
            db.manifest.vae.l2 = r.vae_l2;
            db.manifest.vae.flushing = None;
            db.manifest.free_extents = r.free_extents;
            db.manifest.quarantine_extents = r.quarantine_extents;
            db.manifest.arena_chunks = r.arena_chunks;
            db.ckpt_arena_watermark = r.snap_arena_end;
            db.superblock.seq = r.new_seq;
            db.superblock.next_page = r.new_next_page;
            db.superblock.manifest_page = r.manifest_page;
            db.superblock.manifest_len = r.manifest_len;
            db.superblock.arena_page = r.arena_page;
            db.superblock.arena_len = r.arena_len;
            db.superblock.prev_commit_hash = r.prev_commit_hash;
            db.superblock.root_merkle = r.root_merkle;
            if !r.dead_pages.is_empty() {
                db.cache.evict_pages(&r.dead_pages);
            }
        }
        Ok(())
    }

    fn wait_bg_idle_and_install(&self, db: &mut SlateDb<S>) -> Result<(), SlateError> {
        {
            let mut g = self.bg_state.lock().unwrap();
            while g.in_flight {
                g = self.bg_cv.wait(g).unwrap();
            }
        }
        self.install_completed_if_any(db)
    }

    fn trigger_bg_checkpoint(&self, db: &mut SlateDb<S>) -> Result<(), SlateError> {
        let _ = db.self_drive_adaptive_ave()?;
        let ave_bloom_attrs = db.ave_bloom_attrs();
        db.store.freeze();
        let frozen_eav = Arc::new(std::mem::take(&mut db.manifest.eav.mem));
        let frozen_ave = Arc::new(std::mem::take(&mut db.manifest.ave.mem));
        let frozen_vae = Arc::new(std::mem::take(&mut db.manifest.vae.mem));
        db.manifest.eav.flushing = Some(Arc::clone(&frozen_eav));
        db.manifest.ave.flushing = Some(Arc::clone(&frozen_ave));
        db.manifest.vae.flushing = Some(Arc::clone(&frozen_vae));

        let snap_arena_end = db.store.arena.words.len();
        let new_arena_words = if snap_arena_end > db.ckpt_arena_watermark {
            db.store.arena.words[db.ckpt_arena_watermark..snap_arena_end].to_vec()
        } else {
            Vec::new()
        };
        let sym_schema_bytes = encode_sym_schema(&db.store, &db.schema);
        let sc_bytes = db.schema.encode_bytes(&db.store.syms);
        let old_sb = db.superblock.clone();

        let job = BgCheckpointJob {
            frozen_eav,
            frozen_ave,
            frozen_vae,
            eav_l0: db.manifest.eav.l0.clone(),
            eav_l1: db.manifest.eav.l1.clone(),
            eav_l2: db.manifest.eav.l2.clone(),
            ave_l0: db.manifest.ave.l0.clone(),
            ave_l1: db.manifest.ave.l1.clone(),
            ave_l2: db.manifest.ave.l2.clone(),
            vae_l0: db.manifest.vae.l0.clone(),
            vae_l1: db.manifest.vae.l1.clone(),
            vae_l2: db.manifest.vae.l2.clone(),
            free_extents: db.manifest.free_extents.clone(),
            quarantine_extents: db.manifest.quarantine_extents.clone(),
            arena_chunks: db.manifest.arena_chunks.clone(),
            columnar_segments: db.manifest.columnar_segments.clone(),
            ts_attr: db.manifest.ts_attr,
            ts_epoch_width: db.manifest.ts_epoch_width,
            ts_epochs: db.manifest.ts_epochs.clone(),
            wide_groups: db.manifest.wide_groups.clone(),
            wide_chunks: db.manifest.wide_chunks.clone(),
            sketches: db.manifest.sketches.clone(),
            blobs: db.manifest.blobs.clone(),
            long_keys: db.manifest.long_keys.clone(),
            auto_demoted_ave: db.manifest.auto_demoted_ave.clone(),
            columnar_seq: db.manifest.columnar_seq,
            ave_bloom_attrs,
            ckpt_arena_watermark: db.ckpt_arena_watermark,
            snap_arena_end,
            new_arena_words,
            sym_schema_bytes,
            sc_bytes,
            old_sb,
            snap_live_seq: db.live_seq,
            snap_next_eid: db.superblock.next_eid,
        };

        // Advance WAL immediately to the opposite ping-pong half so writers keep moving.
        db.superblock.wal_epoch += 1;
        db.wal_cursor = 0;
        db.wal_seq = 0;
        db.last_wal_hash = [0u8; 32];
        db.wal_arena_watermark = snap_arena_end;
        db.wal_sym_watermark = db.store.syms.symbols.len();
        db.pending_wal_schemas.clear();
        db.pending_wal_blobs.clear();

        let mut g = self.bg_state.lock().unwrap();
        g.job = Some(job);
        g.in_flight = true;
        self.bg_cv.notify_all();
        Ok(())
    }

    fn commit_group_wal_or_bg(&self, db: &mut SlateDb<S>, eav_batch: &[EavEntry]) -> Result<(), SlateError> {
        self.install_completed_if_any(db)?;
        if !self.has_bg_worker {
            return db.commit_wal_or_checkpoint(eav_batch);
        }

        let (wal_start, wal_cap) = wal_half_bounds(db.superblock.wal_pages, db.superblock.wal_epoch);
        let new_words_len = db.store.arena.words.len().saturating_sub(db.wal_arena_watermark);
        let min_payload_bytes = 24 + new_words_len * 8 + eav_batch.len() * 25;
        let est_pages = ((min_payload_bytes + WAL_HEADER_SIZE + PAGE_SIZE - 1) / PAGE_SIZE) as u64;

        if est_pages > wal_cap {
            self.wait_bg_idle_and_install(db)?;
            db.live_seq += 1;
            return db.flush_and_commit();
        }

        if db.wal_cursor + est_pages > wal_cap {
            // Current half cannot fit this frame: wait for any prior bg checkpoint to complete,
            // then flush & commit synchronously so the current batch is 100% durable before returning.
            self.wait_bg_idle_and_install(db)?;
            db.live_seq += 1;
            return db.flush_and_commit();
        }

        let wal_rem_pages = wal_cap.saturating_sub(db.wal_cursor);
        let delta = WalDeltaRef {
            new_syms: &db.store.syms.symbols[db.wal_sym_watermark..],
            new_schemas: &db.pending_wal_schemas,
            word_start: db.wal_arena_watermark as u64,
            new_words: &db.store.arena.words[db.wal_arena_watermark..],
            eav_entries: eav_batch,
            new_blobs: &db.pending_wal_blobs,
        };
        match write_wal_delta_with_scratch(
            &mut db.storage,
            &mut db.wal_scratch,
            wal_start,
            db.wal_cursor,
            wal_rem_pages,
            db.superblock.wal_epoch,
            db.wal_seq + 1,
            db.last_wal_hash,
            db.superblock.next_eid,
            &delta,
        )? {
            Some((written_pages, frame_hash)) => {
                db.wal_cursor += written_pages as u64;
                db.wal_seq += 1;
                db.live_seq += 1;
                db.last_wal_hash = frame_hash;
                db.wal_arena_watermark = db.store.arena.words.len();
                db.wal_sym_watermark = db.store.syms.symbols.len();
                db.pending_wal_schemas.clear();
                db.pending_wal_blobs.clear();
                db.store.freeze();

                // Soft watermark: kick off async checkpoint at 50% of current WAL half
                // if no checkpoint is already running.
                if db.wal_cursor >= wal_cap / 2 {
                    let bg_busy = self.bg_state.lock().unwrap().in_flight;
                    if !bg_busy {
                        self.trigger_bg_checkpoint(db)?;
                    }
                }
            }
            None => {
                self.wait_bg_idle_and_install(db)?;
                db.live_seq += 1;
                db.flush_and_commit()?;
            }
        }
        Ok(())
    }

    pub fn attr_handle(&self, name: &str) -> Result<AttrHandle, SlateError> {
        let mut db = self.db.lock().unwrap();
        db.attr_handle(name)
    }

    pub fn transact(&self, tx: TxBuilder) -> Result<TxReport, SlateError> {
        self.submit_pending(PendingKind::Builder(tx))
    }

    pub fn transact_typed(&self, batch: TypedTxBatch) -> Result<TxReport, SlateError> {
        self.submit_pending(PendingKind::Typed(batch))
    }

    fn submit_pending(&self, kind: PendingKind) -> Result<TxReport, SlateError> {
        let my_ticket: u64;
        {
            let mut q = self.queue.lock().unwrap();
            my_ticket = q.next_ticket;
            q.next_ticket += 1;
            q.pending.push(PendingTx { ticket: my_ticket, kind });

            loop {
                if let Some(res) = q.results.remove(&my_ticket) {
                    return res;
                }
                if !q.leader_active {
                    break;
                }
                q = self.queue_cv.wait(q).unwrap();
            }

            q.leader_active = true;
        }

        let mut guard = LeaderGuard {
            owner: self,
            active: true,
        };

        let batch = {
            let mut q = self.queue.lock().unwrap();
            std::mem::take(&mut q.pending)
        };

        let mut staged_results: Vec<(u64, Result<TxReport, SlateError>)> =
            Vec::with_capacity(batch.len());
        let mut combined_eav: Vec<EavEntry> = Vec::new();
        let mut any_ok = false;

        {
            let mut db = self.db.lock().unwrap();
            if let Err(e) = self.install_completed_if_any(&mut db) {
                let mut my_res = Err(e.clone());
                let mut q = self.queue.lock().unwrap();
                for item in batch {
                    let r = Err(e.clone());
                    if item.ticket == my_ticket {
                        my_res = r;
                    } else {
                        q.results.insert(item.ticket, r);
                    }
                }
                q.leader_active = false;
                guard.active = false;
                self.queue_cv.notify_all();
                return my_res;
            }

            for item in batch {
                let staged = match item.kind {
                    PendingKind::Builder(tx) => db.transact_staged(tx),
                    PendingKind::Typed(tb) => db.transact_typed_staged(&tb),
                };
                match staged {
                    Ok((rep, eav)) => {
                        any_ok = true;
                        combined_eav.extend(eav);
                        staged_results.push((item.ticket, Ok(rep)));
                    }
                    Err(e) => {
                        staged_results.push((item.ticket, Err(e)));
                    }
                }
            }

            let needs_wal = any_ok
                || db.store.arena.words.len() > db.wal_arena_watermark
                || db.store.syms.symbols.len() > db.wal_sym_watermark
                || !db.pending_wal_schemas.is_empty();

            if needs_wal {
                match self.commit_group_wal_or_bg(&mut db, &combined_eav) {
                    Ok(()) => {
                        let seq = db.live_seq;
                        for (_, res) in &mut staged_results {
                            if let Ok(rep) = res {
                                rep.commit_seq = seq;
                            }
                        }
                    }
                    Err(e) => {
                        for (_, res) in &mut staged_results {
                            if res.is_ok() {
                                *res = Err(e.clone());
                            }
                        }
                    }
                }
            }
        }

        let mut my_res = Err(SlateError::CorruptState("missing leader ticket".to_string()));
        {
            let mut q = self.queue.lock().unwrap();
            for (ticket, res) in staged_results {
                if ticket == my_ticket {
                    my_res = res;
                } else {
                    q.results.insert(ticket, res);
                }
            }
            q.leader_active = false;
            guard.active = false;
            self.queue_cv.notify_all();
        }
        my_res
    }

    pub fn define_attr(&self, name: &str, schema: AttrSchema) -> Option<u32> {
        let mut db = self.db.lock().unwrap();
        db.define_attr(name, schema)
    }

    pub fn flush_and_commit(&self) -> Result<(), SlateError> {
        let mut db = self.db.lock().unwrap();
        self.wait_bg_idle_and_install(&mut db)?;
        db.flush_and_commit()
    }

    pub fn compact_scrub(&self) -> Result<(), SlateError> {
        let mut db = self.db.lock().unwrap();
        self.wait_bg_idle_and_install(&mut db)?;
        db.compact_scrub()
    }

    pub fn verify_all_checksums(&self) -> Result<(), SlateError> {
        let mut db = self.db.lock().unwrap();
        self.wait_bg_idle_and_install(&mut db)?;
        db.verify_all_checksums()
    }

    pub fn snapshot(&self) -> Result<SlateSnapshot, SlateError> {
        let mut db = self.db.lock().unwrap();
        self.install_completed_if_any(&mut db)?;
        Ok(db.snapshot())
    }

    pub fn query(&self, q: &Query, binds: &[Bind]) -> Result<(StrataStore, StrataRef), SlateError> {
        let mut db = self.db.lock().unwrap();
        self.install_completed_if_any(&mut db)?;
        if db.has_demoted_ave_with_reads() {
            let _ = db.self_drive_adaptive_ave()?;
        }
        db.query(q, binds)
    }

    pub fn prepare(&self, q: &Query) -> Result<PreparedQuery, SlateError> {
        let mut db = self.db.lock().unwrap();
        self.install_completed_if_any(&mut db)?;
        Ok(db.prepare(q))
    }

    pub fn with_db<F, R>(&self, f: F) -> Result<R, SlateError>
    where
        F: FnOnce(&mut SlateDb<S>) -> R,
    {
        let mut db = self.db.lock().unwrap();
        self.install_completed_if_any(&mut db)?;
        Ok(f(&mut db))
    }

    pub fn commit_seq(&self) -> u64 {
        self.db.lock().unwrap().commit_seq()
    }
}

impl<S: Storage + Send + 'static> Drop for GroupCommitDb<S> {
    fn drop(&mut self) {
        if let Some(handle) = self.bg_thread.take() {
            {
                let mut g = self.bg_state.lock().unwrap();
                g.shutdown = true;
                self.bg_cv.notify_all();
            }
            let _ = handle.join();
            if let Ok(mut db) = self.db.lock() {
                let _ = self.install_completed_if_any(&mut db);
            }
        }
    }
}
