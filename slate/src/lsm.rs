use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex};
use crate::block::{
    AveBlock, AveEntry, BlockBloom, CAP_AVE, CAP_EAV, CAP_VAE, EXTENT_MAX_PAGES, EavBlock,
    EavEntry, OP_ASSERT, OP_RETRACT, PAGE_SIZE, VaeBlock, VaeEntry, bloom_hash_ak,
    bloom_hash_u64, cmp_ave_key, cmp_eav_key, cmp_vae_key, decode_ave_block, decode_eav_block,
    decode_vae_block, encode_ave_block, encode_eav_block, encode_vae_block, extent_sub_page,
};
use crate::collation::{CollationKey16, cmp_key16};
use crate::column::{decode_column_u64, encode_best_u64};
use crate::roaring::RoaringBitmap;
use crate::blob::BlobCatalog;
use crate::long_key::LongKeyIndex;
use crate::sketch::{AttrSketch, EquiDepthHist, HLL_M, HLL_MAX_RHO, HyperLogLog64, MAX_HIST_BUCKETS};
use crate::storage::{Storage, StorageError};

pub const L0_COMPACT_TRIGGER: usize = 4;
pub const L1_MAX_BLOCKS: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArenaChunkMeta {
    pub page_id: u64,
    pub byte_len: u32,
    pub word_start: u64,
    pub word_count: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PageAlloc {
    pub next_page: u64,
    pub min_data_page: u64,
    pub free_extents: Vec<(u64, u64)>,
}

impl PageAlloc {
    pub fn new(next_page: u64, min_data_page: u64, free_extents: Vec<(u64, u64)>) -> Self {
        let mut alloc = Self {
            next_page: next_page.max(min_data_page),
            min_data_page,
            free_extents,
        };
        coalesce_extents(&mut alloc.free_extents, min_data_page);
        alloc
    }

    pub fn alloc_pages(&mut self, count: u64) -> u64 {
        let need = count.max(1);
        for i in 0..self.free_extents.len() {
            let (s, l) = self.free_extents[i];
            if l >= need {
                if l == need {
                    self.free_extents.remove(i);
                } else {
                    self.free_extents[i] = (s + need, l - need);
                }
                return s;
            }
        }
        let p = self.next_page.max(self.min_data_page);
        self.next_page = p + need;
        p
    }
}

pub fn coalesce_extents(extents: &mut Vec<(u64, u64)>, min_data_page: u64) {
    extents.retain(|&(s, l)| s >= min_data_page && l > 0);
    if extents.len() <= 1 {
        return;
    }
    extents.sort_unstable_by_key(|&(s, _)| s);
    let mut write_idx = 0usize;
    for i in 1..extents.len() {
        let (cs, cl) = extents[write_idx];
        let (ns, nl) = extents[i];
        if cs + cl >= ns {
            let end = (cs + cl).max(ns + nl);
            extents[write_idx] = (cs, end - cs);
        } else {
            write_idx += 1;
            extents[write_idx] = (ns, nl);
        }
    }
    extents.truncate(write_idx + 1);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EavBlockMeta {
    pub page_id: u64,
    pub level: u8,
    pub count: u32,
    pub assert_count: u32,
    pub min_e: u64,
    pub min_a: u32,
    pub min_v: u64,
    pub max_e: u64,
    pub max_a: u32,
    pub max_v: u64,
    pub bloom: Option<BlockBloom>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AveBlockMeta {
    pub page_id: u64,
    pub level: u8,
    pub count: u32,
    pub assert_count: u32,
    pub min_a: u32,
    pub min_k: CollationKey16,
    pub min_e: u64,
    pub min_v: u64,
    pub max_a: u32,
    pub max_k: CollationKey16,
    pub max_e: u64,
    pub max_v: u64,
    pub bloom: Option<BlockBloom>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VaeBlockMeta {
    pub page_id: u64,
    pub level: u8,
    pub count: u32,
    pub assert_count: u32,
    pub min_vr: u64,
    pub min_a: u32,
    pub min_e: u64,
    pub max_vr: u64,
    pub max_a: u32,
    pub max_e: u64,
}

#[derive(Default)]
struct BlockCacheShard {
    eav: HashMap<u64, Arc<EavBlock>>,
    ave: HashMap<u64, Arc<AveBlock>>,
    vae: HashMap<u64, Arc<VaeBlock>>,
}

const CACHE_SHARDS: usize = 16;

/// Thread-safe, 16-way sharded zero-copy `Arc<Block>` cache.
pub struct BlockCache {
    shards: [Mutex<BlockCacheShard>; CACHE_SHARDS],
}

impl Default for BlockCache {
    fn default() -> Self {
        Self::new()
    }
}

impl BlockCache {
    pub fn new() -> Self {
        Self {
            shards: std::array::from_fn(|_| Mutex::new(BlockCacheShard::default())),
        }
    }

    pub fn clear(&self) {
        for s in &self.shards {
            let mut g = s.lock().unwrap();
            g.eav.clear();
            g.ave.clear();
            g.vae.clear();
        }
    }

    #[inline]
    fn shard(&self, page_id: u64) -> &Mutex<BlockCacheShard> {
        let h = (page_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 60) as usize;
        &self.shards[h & (CACHE_SHARDS - 1)]
    }

    pub fn get_eav(&self, storage: &dyn Storage, page_id: u64) -> Result<Arc<EavBlock>, StorageError> {
        {
            let guard = self.shard(page_id).lock().unwrap();
            if let Some(b) = guard.eav.get(&page_id) {
                return Ok(Arc::clone(b));
            }
        }
        let mut page = [0u8; PAGE_SIZE];
        storage.read_page(page_id, &mut page)?;
        let blk = decode_eav_block(&page).ok_or(StorageError::ChecksumMismatch)?;
        let arc = Arc::new(blk);
        let mut guard = self.shard(page_id).lock().unwrap();
        let entry = guard.eav.entry(page_id).or_insert_with(|| Arc::clone(&arc));
        Ok(Arc::clone(entry))
    }

    pub fn get_ave(&self, storage: &dyn Storage, page_id: u64) -> Result<Arc<AveBlock>, StorageError> {
        {
            let guard = self.shard(page_id).lock().unwrap();
            if let Some(b) = guard.ave.get(&page_id) {
                return Ok(Arc::clone(b));
            }
        }
        let mut page = [0u8; PAGE_SIZE];
        storage.read_page(page_id, &mut page)?;
        let blk = decode_ave_block(&page).ok_or(StorageError::ChecksumMismatch)?;
        let arc = Arc::new(blk);
        let mut guard = self.shard(page_id).lock().unwrap();
        let entry = guard.ave.entry(page_id).or_insert_with(|| Arc::clone(&arc));
        Ok(Arc::clone(entry))
    }

    pub fn get_vae(&self, storage: &dyn Storage, page_id: u64) -> Result<Arc<VaeBlock>, StorageError> {
        {
            let guard = self.shard(page_id).lock().unwrap();
            if let Some(b) = guard.vae.get(&page_id) {
                return Ok(Arc::clone(b));
            }
        }
        let mut page = [0u8; PAGE_SIZE];
        storage.read_page(page_id, &mut page)?;
        let blk = decode_vae_block(&page).ok_or(StorageError::ChecksumMismatch)?;
        let arc = Arc::new(blk);
        let mut guard = self.shard(page_id).lock().unwrap();
        let entry = guard.vae.entry(page_id).or_insert_with(|| Arc::clone(&arc));
        Ok(Arc::clone(entry))
    }

    pub fn put_eav(&self, page_id: u64, blk: Arc<EavBlock>) {
        self.shard(page_id).lock().unwrap().eav.insert(page_id, blk);
    }

    pub fn put_ave(&self, page_id: u64, blk: Arc<AveBlock>) {
        self.shard(page_id).lock().unwrap().ave.insert(page_id, blk);
    }

    pub fn put_vae(&self, page_id: u64, blk: Arc<VaeBlock>) {
        self.shard(page_id).lock().unwrap().vae.insert(page_id, blk);
    }

    pub fn remove_eav(&self, page_id: u64) {
        self.shard(page_id).lock().unwrap().eav.remove(&page_id);
    }

    pub fn remove_ave(&self, page_id: u64) {
        self.shard(page_id).lock().unwrap().ave.remove(&page_id);
    }

    pub fn evict_pages(&self, pages: &[u64]) {
        for &p in pages {
            let mut guard = self.shard(p).lock().unwrap();
            guard.eav.remove(&p);
            guard.ave.remove(&p);
            guard.vae.remove(&p);
        }
    }
}

// ============================================================================
// MemTable: Flat Geometric Sorted-Run Slab (replaces per-datom BTreeMap)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemTable<T> {
    /// Sorted, key-deduplicated runs ordered oldest (index 0) to newest (last).
    pub runs: Vec<Vec<T>>,
    pub total_entries: usize,
}

impl<T> Default for MemTable<T> {
    fn default() -> Self {
        Self {
            runs: Vec::new(),
            total_entries: 0,
        }
    }
}

fn sort_and_dedup_last<T: Copy, C, K>(v: &mut Vec<T>, cmp: C, same_key: K)
where
    C: Fn(&T, &T) -> Ordering,
    K: Fn(&T, &T) -> bool,
{
    if v.len() <= 1 {
        return;
    }
    v.sort_by(|a, b| cmp(a, b));
    let mut w = 0usize;
    for i in 0..v.len() {
        if i + 1 == v.len() || !same_key(&v[i], &v[i + 1]) {
            if w != i {
                v[w] = v[i];
            }
            w += 1;
        }
    }
    v.truncate(w);
}

fn merge_two_sorted_keep_newer<T: Copy, C>(older: &[T], newer: &[T], cmp: C) -> Vec<T>
where
    C: Fn(&T, &T) -> Ordering,
{
    let mut out = Vec::with_capacity(older.len() + newer.len());
    let mut i = 0usize;
    let mut j = 0usize;
    while i < older.len() && j < newer.len() {
        match cmp(&older[i], &newer[j]) {
            Ordering::Less => {
                out.push(older[i]);
                i += 1;
            }
            Ordering::Greater => {
                out.push(newer[j]);
                j += 1;
            }
            Ordering::Equal => {
                out.push(newer[j]);
                i += 1;
                j += 1;
            }
        }
    }
    if i < older.len() {
        out.extend_from_slice(&older[i..]);
    }
    if j < newer.len() {
        out.extend_from_slice(&newer[j..]);
    }
    out
}

impl<T: Copy> MemTable<T> {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.total_entries == 0
    }

    pub fn push_batch<C, K>(&mut self, mut batch: Vec<T>, cmp: C, same_key: K)
    where
        C: Fn(&T, &T) -> Ordering,
        K: Fn(&T, &T) -> bool,
    {
        if batch.is_empty() {
            return;
        }
        sort_and_dedup_last(&mut batch, &cmp, same_key);
        if batch.len() <= 128 && self.runs.last().map_or(false, |r| r.len() <= 256) {
            let older = self.runs.pop().unwrap();
            let merged = merge_two_sorted_keep_newer(&older, &batch, &cmp);
            self.runs.push(merged);
        } else {
            self.runs.push(batch);
        }
        while self.runs.len() >= 2 {
            let n = self.runs.len();
            if self.runs[n - 1].len() * 2 >= self.runs[n - 2].len() || n > 8 {
                let newer = self.runs.pop().unwrap();
                let older = self.runs.pop().unwrap();
                let merged = merge_two_sorted_keep_newer(&older, &newer, &cmp);
                self.runs.push(merged);
            } else {
                break;
            }
        }
        self.total_entries = self.runs.iter().map(|r| r.len()).sum();
    }

    pub fn has_range<Lo, Hi>(&self, lo_pred: Lo, hi_pred: Hi) -> bool
    where
        Lo: Fn(&T) -> bool,
        Hi: Fn(&T) -> bool,
    {
        for r in &self.runs {
            let lo = r.partition_point(&lo_pred);
            if lo < r.len() && hi_pred(&r[lo]) {
                return true;
            }
        }
        false
    }

    pub fn collect_range_runs<Lo, Hi>(
        &self,
        lo_pred: Lo,
        hi_pred: Hi,
        out_newest_first: &mut Vec<Vec<T>>,
    ) where
        Lo: Fn(&T) -> bool,
        Hi: Fn(&T) -> bool,
    {
        for r in self.runs.iter().rev() {
            let lo = r.partition_point(&lo_pred);
            if lo < r.len() && hi_pred(&r[lo]) {
                let hi = lo + r[lo..].partition_point(&hi_pred);
                out_newest_first.push(r[lo..hi].to_vec());
            }
        }
    }

    pub fn visit_range_live<Lo, Hi, C, K, IsAssert, F>(
        &self,
        lo_pred: Lo,
        hi_pred: Hi,
        cmp: C,
        same_key: K,
        is_assert: IsAssert,
        mut f: F,
    ) where
        Lo: Fn(&T) -> bool,
        Hi: Fn(&T) -> bool,
        C: Fn(&T, &T) -> Ordering,
        K: Fn(&T, &T) -> bool,
        IsAssert: Fn(&T) -> bool,
        F: FnMut(&T) -> bool,
    {
        if self.runs.is_empty() {
            return;
        }
        if self.runs.len() == 1 {
            let r = &self.runs[0];
            let lo = r.partition_point(&lo_pred);
            for x in &r[lo..] {
                if !hi_pred(x) {
                    break;
                }
                if is_assert(x) && !f(x) {
                    break;
                }
            }
            return;
        }
        if self.runs.len() <= 16 {
            let mut active: [(&[T], usize); 16] = [(&[], 0); 16];
            let mut active_cnt = 0usize;
            for r in &self.runs {
                let lo = r.partition_point(&lo_pred);
                if lo < r.len() && hi_pred(&r[lo]) {
                    let hi = lo + r[lo..].partition_point(&hi_pred);
                    active[active_cnt] = (&r[lo..hi], 0);
                    active_cnt += 1;
                }
            }
            if active_cnt == 0 {
                return;
            }
            if active_cnt == 1 {
                for x in active[0].0 {
                    if is_assert(x) && !f(x) {
                        break;
                    }
                }
                return;
            }
            loop {
                let mut min_item: Option<T> = None;
                for idx in 0..active_cnt {
                    let (sl, pos) = active[idx];
                    if pos < sl.len() {
                        let cand = sl[pos];
                        min_item = match min_item {
                            None => Some(cand),
                            Some(m) if cmp(&cand, &m) == Ordering::Less => Some(cand),
                            Some(m) => Some(m),
                        };
                    }
                }
                let min_val = match min_item {
                    Some(v) => v,
                    None => break,
                };
                let mut chosen: Option<T> = None;
                for idx in 0..active_cnt {
                    let (sl, ref mut pos) = active[idx];
                    if *pos < sl.len() && same_key(&sl[*pos], &min_val) {
                        chosen = Some(sl[*pos]);
                        *pos += 1;
                    }
                }
                if let Some(ch) = chosen {
                    if is_assert(&ch) && !f(&ch) {
                        break;
                    }
                }
            }
            return;
        }
        let mut active: Vec<(&[T], usize)> = Vec::with_capacity(self.runs.len());
        for r in &self.runs {
            let lo = r.partition_point(&lo_pred);
            if lo < r.len() && hi_pred(&r[lo]) {
                let hi = lo + r[lo..].partition_point(&hi_pred);
                active.push((&r[lo..hi], 0));
            }
        }
        if active.is_empty() {
            return;
        }
        if active.len() == 1 {
            for x in active[0].0 {
                if is_assert(x) && !f(x) {
                    break;
                }
            }
            return;
        }
        loop {
            let mut min_item: Option<T> = None;
            for &(sl, pos) in &active {
                if pos < sl.len() {
                    let cand = sl[pos];
                    min_item = match min_item {
                        None => Some(cand),
                        Some(m) if cmp(&cand, &m) == Ordering::Less => Some(cand),
                        Some(m) => Some(m),
                    };
                }
            }
            let min_val = match min_item {
                Some(v) => v,
                None => break,
            };
            let mut chosen: Option<T> = None;
            // active is ordered oldest -> newest, so overwriting `chosen` picks newest run!
            for (sl, pos) in &mut active {
                if *pos < sl.len() && same_key(&sl[*pos], &min_val) {
                    chosen = Some(sl[*pos]);
                    *pos += 1;
                }
            }
            if let Some(ch) = chosen {
                if is_assert(&ch) && !f(&ch) {
                    break;
                }
            }
        }
    }

    pub fn count_range_capped<Lo, Hi>(&self, lo_pred: Lo, hi_pred: Hi, cap: usize) -> u64
    where
        Lo: Fn(&T) -> bool,
        Hi: Fn(&T) -> bool,
    {
        let mut tot = 0usize;
        for r in &self.runs {
            let lo = r.partition_point(&lo_pred);
            if lo < r.len() && hi_pred(&r[lo]) {
                let hi = lo + r[lo..].partition_point(&hi_pred);
                tot += hi - lo;
                if tot >= cap {
                    return cap as u64;
                }
            }
        }
        tot as u64
    }

    pub fn to_sorted_vec<C>(&self, cmp: C) -> Vec<T>
    where
        C: Fn(&T, &T) -> Ordering,
    {
        if self.runs.is_empty() {
            return Vec::new();
        }
        if self.runs.len() == 1 {
            return self.runs[0].clone();
        }
        let mut cur = self.runs[0].clone();
        for r in &self.runs[1..] {
            cur = merge_two_sorted_keep_newer(&cur, r, &cmp);
        }
        cur
    }

    pub fn into_sorted_vec<C>(mut self, cmp: C) -> Vec<T>
    where
        C: Fn(&T, &T) -> Ordering,
    {
        if self.runs.is_empty() {
            return Vec::new();
        }
        if self.runs.len() == 1 {
            return self.runs.pop().unwrap();
        }
        let mut it = self.runs.into_iter();
        let mut cur = it.next().unwrap();
        for r in it {
            cur = merge_two_sorted_keep_newer(&cur, &r, &cmp);
        }
        cur
    }
}

// ============================================================================
// EavGroove
// ============================================================================

#[derive(Clone, Default)]
pub struct EavGroove {
    pub mem: MemTable<EavEntry>,
    pub flushing: Option<Arc<MemTable<EavEntry>>>,
    pub l0: Vec<Vec<EavBlockMeta>>,
    pub l1: Vec<EavBlockMeta>,
    pub l2: Vec<EavBlockMeta>,
}

fn eav_ord(x: &EavEntry, y: &EavEntry) -> std::cmp::Ordering {
    match cmp_eav_key(x.e, x.a, x.v, y.e, y.a, y.v) {
        -1 => std::cmp::Ordering::Less,
        0 => std::cmp::Ordering::Equal,
        _ => std::cmp::Ordering::Greater,
    }
}

#[inline]
fn eav_same_key(x: &EavEntry, y: &EavEntry) -> bool {
    x.e == y.e && x.a == y.a && x.v == y.v
}

fn merge_eav_runs(mut runs: Vec<Vec<EavEntry>>, drop_tombstones: bool) -> Vec<EavEntry> {
    if runs.is_empty() {
        return Vec::new();
    }
    if runs.len() == 1 {
        let mut r = runs.pop().unwrap();
        if drop_tombstones {
            r.retain(|x| x.op != OP_RETRACT);
        }
        return r;
    }
    // Runs are ordered newest-first: runs[0] is newest.
    // Tag entries with (entry, priority = run_idx), sort stably, keep lowest run_idx per (e, a, v).
    let total: usize = runs.iter().map(|r| r.len()).sum();
    let mut tagged: Vec<(EavEntry, usize)> = Vec::with_capacity(total);
    for (pri, run) in runs.into_iter().enumerate() {
        for ent in run {
            tagged.push((ent, pri));
        }
    }
    tagged.sort_by(|(xa, pa), (xb, pb)| eav_ord(xa, xb).then_with(|| pa.cmp(pb)));
    let mut out = Vec::with_capacity(tagged.len());
    let mut i = 0;
    while i < tagged.len() {
        let (ent, _) = tagged[i];
        let mut j = i + 1;
        while j < tagged.len() && eav_ord(&tagged[j].0, &ent) == std::cmp::Ordering::Equal {
            j += 1;
        }
        if !(drop_tombstones && ent.op == OP_RETRACT) {
            out.push(ent);
        }
        i = j;
    }
    out
}

fn flush_eav_entries(
    entries: &[EavEntry],
    level: u8,
    alloc: &mut PageAlloc,
    storage: &mut dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<EavBlockMeta>, StorageError> {
    let mut staged: Vec<(EavBlock, EavBlockMeta)> =
        Vec::with_capacity((entries.len() + CAP_EAV - 1) / CAP_EAV);
    let mut off = 0usize;
    while off < entries.len() {
        let end = (off + CAP_EAV).min(entries.len());
        let chunk = &entries[off..end];
        let mut blk = EavBlock::new(level);
        blk.count = chunk.len() as u32;
        let mut asserts = 0u32;
        let mut bloom_opt = if level >= 1 { Some(BlockBloom::empty()) } else { None };
        for (idx, ent) in chunk.iter().enumerate() {
            blk.e[idx] = ent.e;
            blk.a[idx] = ent.a;
            blk.op[idx] = ent.op;
            blk.v[idx] = ent.v;
            if ent.op == OP_ASSERT {
                asserts += 1;
                if let Some(ref mut bm) = bloom_opt {
                    bm.insert_hash(bloom_hash_u64(ent.e));
                }
            }
        }
        let first = chunk[0];
        let last = chunk[chunk.len() - 1];
        let meta = EavBlockMeta {
            page_id: 0,
            level,
            count: chunk.len() as u32,
            assert_count: asserts,
            min_e: first.e,
            min_a: first.a,
            min_v: first.v,
            max_e: last.e,
            max_a: last.a,
            max_v: last.v,
            bloom: bloom_opt,
        };
        staged.push((blk, meta));
        off = end;
    }

    let mut metas = Vec::with_capacity(staged.len());
    if level == 0 {
        for (blk, mut meta) in staged {
            let pid = alloc.alloc_pages(1);
            let page = encode_eav_block(&blk);
            storage.write_page(pid, &page)?;
            cache.put_eav(pid, Arc::new(blk));
            meta.page_id = pid;
            metas.push(meta);
        }
        return Ok(metas);
    }

    let mut idx = 0usize;
    while idx < staged.len() {
        let take = EXTENT_MAX_PAGES.min(staged.len() - idx);
        let base_pid = alloc.alloc_pages(take as u64);
        let mut ext_buf = vec![0u8; take * PAGE_SIZE];
        for j in 0..take {
            let page = encode_eav_block(&staged[idx + j].0);
            ext_buf[j * PAGE_SIZE..(j + 1) * PAGE_SIZE].copy_from_slice(&page);
        }
        storage.write_pages_contiguous(base_pid, &ext_buf)?;
        for j in 0..take {
            let pid = extent_sub_page(base_pid, j, take);
            let (blk, mut meta) = std::mem::replace(
                &mut staged[idx + j],
                (
                    EavBlock::new(0),
                    EavBlockMeta {
                        page_id: 0,
                        level: 0,
                        count: 0,
                        assert_count: 0,
                        min_e: 0,
                        min_a: 0,
                        min_v: 0,
                        max_e: 0,
                        max_a: 0,
                        max_v: 0,
                        bloom: None,
                    },
                ),
            );
            meta.page_id = pid;
            cache.put_eav(pid, Arc::new(blk));
            metas.push(meta);
        }
        idx += take;
    }
    Ok(metas)
}

fn read_eav_run_range(
    metas: &[EavBlockMeta],
    lo_e: u64,
    lo_a: u32,
    lo_v: u64,
    hi_e: u64,
    hi_a: u32,
    hi_v: u64,
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<EavEntry>, StorageError> {
    let mut out = Vec::new();
    let e_bloom = if lo_e == hi_e { Some(bloom_hash_u64(lo_e)) } else { None };
    let first = metas.partition_point(|m| cmp_eav_key(m.max_e, m.max_a, m.max_v, lo_e, lo_a, lo_v) < 0);
    for m in &metas[first..] {
        if cmp_eav_key(m.min_e, m.min_a, m.min_v, hi_e, hi_a, hi_v) > 0 {
            break;
        }
        if let (Some(h), Some(ref b)) = (e_bloom, m.bloom) {
            if !b.may_contain_hash(h) {
                continue;
            }
        }
        let blk = cache.get_eav(storage, m.page_id)?;
        let start = blk.lower_bound(lo_e, lo_a, lo_v);
        let n = blk.count as usize;
        for idx in start..n {
            if cmp_eav_key(blk.e[idx], blk.a[idx], blk.v[idx], hi_e, hi_a, hi_v) > 0 {
                break;
            }
            out.push(EavEntry {
                e: blk.e[idx],
                a: blk.a[idx],
                v: blk.v[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

fn read_all_eav_blocks(
    metas: &[EavBlockMeta],
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<EavEntry>, StorageError> {
    let mut out = Vec::new();
    for m in metas {
        let blk = cache.get_eav(storage, m.page_id)?;
        for idx in 0..(blk.count as usize) {
            out.push(EavEntry {
                e: blk.e[idx],
                a: blk.a[idx],
                v: blk.v[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

impl EavGroove {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.mem.is_empty()
            && self.flushing.as_ref().map_or(true, |fl| fl.is_empty())
            && self.l0.is_empty()
            && self.l1.is_empty()
            && self.l2.is_empty()
    }

    pub fn apply_batch(&mut self, batch: Vec<EavEntry>) {
        self.mem.push_batch(batch, eav_ord, eav_same_key);
    }

    pub fn flush_mem_table_to_l0(
        &mut self,
        mem: &MemTable<EavEntry>,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if mem.is_empty() {
            return Ok(());
        }
        let entries = mem.to_sorted_vec(eav_ord);
        let metas = flush_eav_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn flush_mem(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if self.mem.is_empty() {
            return Ok(());
        }
        let entries = std::mem::take(&mut self.mem).into_sorted_vec(eav_ord);
        let metas = flush_eav_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn maybe_compact(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        if self.l0.len() >= L0_COMPACT_TRIGGER {
            let mut runs = Vec::new();
            let l0_runs = std::mem::take(&mut self.l0);
            for run in l0_runs.into_iter().rev() {
                for m in &run {
                    dead_pages.push(m.page_id);
                }
                runs.push(read_all_eav_blocks(&run, storage, cache)?);
            }
            let old_l1 = std::mem::take(&mut self.l1);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_eav_blocks(&old_l1, storage, cache)?);
            let drop_tomb = self.l2.is_empty();
            let merged = merge_eav_runs(runs, drop_tomb);
            self.l1 = flush_eav_entries(&merged, 1, alloc, storage, cache)?;
        }
        if self.l1.len() > L1_MAX_BLOCKS {
            let old_l1 = std::mem::take(&mut self.l1);
            let old_l2 = std::mem::take(&mut self.l2);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            for m in &old_l2 {
                dead_pages.push(m.page_id);
            }
            let r1 = read_all_eav_blocks(&old_l1, storage, cache)?;
            let r2 = read_all_eav_blocks(&old_l2, storage, cache)?;
            let merged = merge_eav_runs(vec![r1, r2], true);
            self.l2 = flush_eav_entries(&merged, 2, alloc, storage, cache)?;
        }
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn compact_all(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        let mut runs = Vec::new();
        if !self.mem.is_empty() {
            let mem_run = std::mem::take(&mut self.mem).into_sorted_vec(eav_ord);
            runs.push(mem_run);
        }
        let l0_runs = std::mem::take(&mut self.l0);
        for run in l0_runs.into_iter().rev() {
            for m in &run {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_eav_blocks(&run, storage, cache)?);
        }
        let old_l1 = std::mem::take(&mut self.l1);
        for m in &old_l1 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_eav_blocks(&old_l1, storage, cache)?);
        let old_l2 = std::mem::take(&mut self.l2);
        for m in &old_l2 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_eav_blocks(&old_l2, storage, cache)?);
        let merged = merge_eav_runs(runs, true);
        self.l2 = flush_eav_entries(&merged, 2, alloc, storage, cache)?;
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn scan_range(
        &self,
        lo_e: u64,
        lo_a: u32,
        lo_v: u64,
        hi_e: u64,
        hi_a: u32,
        hi_v: u64,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<EavEntry>, StorageError> {
        let mut runs = Vec::new();
        // mem (newest)
        if !self.mem.is_empty() && (lo_e, lo_a, lo_v) <= (hi_e, hi_a, hi_v) {
            self.mem.collect_range_runs(
                |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
                |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
                &mut runs,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() && (lo_e, lo_a, lo_v) <= (hi_e, hi_a, hi_v) {
                fl.collect_range_runs(
                    |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
                    |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
                    &mut runs,
                );
            }
        }
        for run in self.l0.iter().rev() {
            let r = read_eav_run_range(run, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, storage, cache)?;
            if !r.is_empty() {
                runs.push(r);
            }
        }
        let r1 = read_eav_run_range(&self.l1, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, storage, cache)?;
        if !r1.is_empty() {
            runs.push(r1);
        }
        let r2 = read_eav_run_range(&self.l2, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, storage, cache)?;
        if !r2.is_empty() {
            runs.push(r2);
        }
        Ok(merge_eav_runs(runs, true))
    }

    pub fn scan_entity(
        &self,
        e: u64,
        a_opt: Option<u32>,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<EavEntry>, StorageError> {
        match a_opt {
            Some(a) => self.scan_range(e, a, 0, e, a, u64::MAX, storage, cache),
            None => self.scan_range(e, 0, 0, e, u32::MAX, u64::MAX, storage, cache),
        }
    }

    pub fn scan_all_live(
        &self,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<EavEntry>, StorageError> {
        self.scan_range(0, 0, 0, u64::MAX, u32::MAX, u64::MAX, storage, cache)
    }

    /// Zero-allocation streaming visitor for `[lo..=hi]` live assertions.
    /// Uses direct memtable or L2 `Arc<EavBlock>` cursors when no other level overlaps.
    pub fn visit_range_live<F>(
        &self,
        lo_e: u64,
        lo_a: u32,
        lo_v: u64,
        hi_e: u64,
        hi_a: u32,
        hi_v: u64,
        storage: &dyn Storage,
        cache: &BlockCache,
        mut f: F,
    ) -> Result<(), StorageError>
    where
        F: FnMut(u64, u32, u64) -> bool,
    {
        if (lo_e, lo_a, lo_v) > (hi_e, hi_a, hi_v) {
            return Ok(());
        }
        if self.flushing.is_none() && self.l0.is_empty() && self.l1.is_empty() && self.l2.is_empty() {
            self.mem.visit_range_live(
                |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
                |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
                eav_ord,
                eav_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.e, x.a, x.v),
            );
            return Ok(());
        }
        let has_mem = self.mem.has_range(
            |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
            |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
        );
        let has_fl = self.flushing.as_ref().map_or(false, |fl| {
            fl.has_range(
                |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
                |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
            )
        });
        let e_bloom = if lo_e == hi_e { Some(bloom_hash_u64(lo_e)) } else { None };
        let has_l0 = self.l0.iter().any(|run| eav_run_overlaps(run, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v));
        let has_l1 = eav_run_overlaps_bloom(&self.l1, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, e_bloom);
        let has_l2 = eav_run_overlaps_bloom(&self.l2, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, e_bloom);

        if has_mem && !has_fl && !has_l0 && !has_l1 && !has_l2 {
            self.mem.visit_range_live(
                |x| cmp_eav_key(x.e, x.a, x.v, lo_e, lo_a, lo_v) < 0,
                |x| cmp_eav_key(x.e, x.a, x.v, hi_e, hi_a, hi_v) <= 0,
                eav_ord,
                eav_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.e, x.a, x.v),
            );
            return Ok(());
        }
        if !has_mem && !has_fl && !has_l0 && !has_l1 {
            if !has_l2 {
                return Ok(());
            }
            let first = self
                .l2
                .partition_point(|m| cmp_eav_key(m.max_e, m.max_a, m.max_v, lo_e, lo_a, lo_v) < 0);
            for m in &self.l2[first..] {
                if cmp_eav_key(m.min_e, m.min_a, m.min_v, hi_e, hi_a, hi_v) > 0 {
                    break;
                }
                if let (Some(h), Some(ref b)) = (e_bloom, m.bloom) {
                    if !b.may_contain_hash(h) {
                        continue;
                    }
                }
                let blk = cache.get_eav(storage, m.page_id)?;
                let start = blk.lower_bound(lo_e, lo_a, lo_v);
                let n = blk.count as usize;
                for idx in start..n {
                    let e = blk.e[idx];
                    let a = blk.a[idx];
                    let v = blk.v[idx];
                    if cmp_eav_key(e, a, v, hi_e, hi_a, hi_v) > 0 {
                        return Ok(());
                    }
                    if blk.op[idx] == OP_ASSERT && !f(e, a, v) {
                        return Ok(());
                    }
                }
            }
            return Ok(());
        }

        let merged = self.scan_range(lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, storage, cache)?;
        for ent in merged {
            if !f(ent.e, ent.a, ent.v) {
                break;
            }
        }
        Ok(())
    }

    pub fn visit_entity_live<F>(
        &self,
        e: u64,
        a_opt: Option<u32>,
        storage: &dyn Storage,
        cache: &BlockCache,
        f: F,
    ) -> Result<(), StorageError>
    where
        F: FnMut(u64, u32, u64) -> bool,
    {
        match a_opt {
            Some(a) => self.visit_range_live(e, a, 0, e, a, u64::MAX, storage, cache, f),
            None => self.visit_range_live(e, 0, 0, e, u32::MAX, u64::MAX, storage, cache, f),
        }
    }

    pub fn estimate_entity(&self, e: u64, a_opt: Option<u32>) -> u64 {
        let (lo_a, hi_a) = match a_opt {
            Some(a) => (a, a),
            None => (0, u32::MAX),
        };
        let mut est = 0u64;
        if !self.mem.is_empty() {
            est += self.mem.count_range_capped(
                |x| cmp_eav_key(x.e, x.a, x.v, e, lo_a, 0) < 0,
                |x| cmp_eav_key(x.e, x.a, x.v, e, hi_a, u64::MAX) <= 0,
                64,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() {
                est += fl.count_range_capped(
                    |x| cmp_eav_key(x.e, x.a, x.v, e, lo_a, 0) < 0,
                    |x| cmp_eav_key(x.e, x.a, x.v, e, hi_a, u64::MAX) <= 0,
                    64,
                );
            }
        }
        for run in &self.l0 {
            for m in run {
                if !(cmp_eav_key(m.max_e, m.max_a, m.max_v, e, lo_a, 0) < 0
                    || cmp_eav_key(m.min_e, m.min_a, m.min_v, e, hi_a, u64::MAX) > 0)
                {
                    est += (m.assert_count as u64).min(16).max(1);
                }
            }
        }
        for metas in [&self.l1, &self.l2] {
            let idx = metas.partition_point(|m| cmp_eav_key(m.max_e, m.max_a, m.max_v, e, lo_a, 0) < 0);
            for m in metas[idx..].iter() {
                if cmp_eav_key(m.min_e, m.min_a, m.min_v, e, hi_a, u64::MAX) > 0 {
                    break;
                }
                est += (m.assert_count as u64).min(16).max(1);
            }
        }
        est
    }

    pub fn total_assert_est(&self) -> u64 {
        let mut tot = self.mem.total_entries as u64;
        if let Some(ref fl) = self.flushing {
            tot += fl.total_entries as u64;
        }
        for run in &self.l0 {
            for m in run {
                tot += m.assert_count as u64;
            }
        }
        for m in &self.l1 {
            tot += m.assert_count as u64;
        }
        for m in &self.l2 {
            tot += m.assert_count as u64;
        }
        tot
    }

    pub fn drop_blocks_strictly_inside(
        &mut self,
        cache: &BlockCache,
        lo_e: u64,
        hi_e: u64,
    ) -> Vec<u64> {
        let mut freed = Vec::new();
        for run in &mut self.l0 {
            run.retain(|m| {
                if m.min_e >= lo_e && m.max_e <= hi_e {
                    cache.remove_eav(m.page_id);
                    freed.push(m.page_id);
                    false
                } else {
                    true
                }
            });
        }
        self.l0.retain(|r| !r.is_empty());
        self.l1.retain(|m| {
            if m.min_e >= lo_e && m.max_e <= hi_e {
                cache.remove_eav(m.page_id);
                freed.push(m.page_id);
                false
            } else {
                true
            }
        });
        self.l2.retain(|m| {
            if m.min_e >= lo_e && m.max_e <= hi_e {
                cache.remove_eav(m.page_id);
                freed.push(m.page_id);
                false
            } else {
                true
            }
        });
        freed
    }
}

// ============================================================================
// AveGroove
// ============================================================================

#[derive(Clone, Default)]
pub struct AveGroove {
    pub mem: MemTable<AveEntry>,
    pub flushing: Option<Arc<MemTable<AveEntry>>>,
    pub l0: Vec<Vec<AveBlockMeta>>,
    pub l1: Vec<AveBlockMeta>,
    pub l2: Vec<AveBlockMeta>,
}

fn ave_ord(x: &AveEntry, y: &AveEntry) -> std::cmp::Ordering {
    match cmp_ave_key(x.a, &x.key16, x.e, x.v, y.a, &y.key16, y.e, y.v) {
        -1 => std::cmp::Ordering::Less,
        0 => std::cmp::Ordering::Equal,
        _ => std::cmp::Ordering::Greater,
    }
}

#[inline]
fn ave_same_key(x: &AveEntry, y: &AveEntry) -> bool {
    x.a == y.a && x.key16.bytes == y.key16.bytes && x.e == y.e && x.v == y.v
}

fn ave_meta_cmp_lo(
    a1: u32, k1: &CollationKey16, e1: u64,
    a2: u32, k2: &CollationKey16, e2: u64,
) -> i8 {
    if a1 < a2 { -1 }
    else if a1 > a2 { 1 }
    else {
        let kc = cmp_key16(k1, k2);
        if kc != 0 { kc }
        else if e1 < e2 { -1 }
        else if e1 > e2 { 1 }
        else { 0 }
    }
}

fn merge_ave_runs(mut runs: Vec<Vec<AveEntry>>, drop_tombstones: bool) -> Vec<AveEntry> {
    if runs.is_empty() {
        return Vec::new();
    }
    if runs.len() == 1 {
        let mut r = runs.pop().unwrap();
        if drop_tombstones {
            r.retain(|x| x.op != OP_RETRACT);
        }
        return r;
    }
    let total: usize = runs.iter().map(|r| r.len()).sum();
    let mut tagged: Vec<(AveEntry, usize)> = Vec::with_capacity(total);
    for (pri, run) in runs.into_iter().enumerate() {
        for ent in run {
            tagged.push((ent, pri));
        }
    }
    tagged.sort_by(|(xa, pa), (xb, pb)| ave_ord(xa, xb).then_with(|| pa.cmp(pb)));
    let mut out = Vec::with_capacity(tagged.len());
    let mut i = 0;
    while i < tagged.len() {
        let ent = tagged[i].0;
        let mut j = i + 1;
        while j < tagged.len() && ave_ord(&tagged[j].0, &ent) == std::cmp::Ordering::Equal {
            j += 1;
        }
        if !(drop_tombstones && ent.op == OP_RETRACT) {
            out.push(ent);
        }
        i = j;
    }
    out
}

fn flush_ave_entries(
    entries: &[AveEntry],
    level: u8,
    alloc: &mut PageAlloc,
    storage: &mut dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<AveBlockMeta>, StorageError> {
    flush_ave_entries_selective(entries, level, alloc, storage, cache, None)
}

fn flush_ave_entries_selective(
    entries: &[AveEntry],
    level: u8,
    alloc: &mut PageAlloc,
    storage: &mut dyn Storage,
    cache: &BlockCache,
    bloom_attrs: Option<&HashSet<u32>>,
) -> Result<Vec<AveBlockMeta>, StorageError> {
    let mut staged: Vec<(AveBlock, AveBlockMeta)> =
        Vec::with_capacity((entries.len() + CAP_AVE - 1) / CAP_AVE);
    let mut off = 0usize;
    while off < entries.len() {
        let end = (off + CAP_AVE).min(entries.len());
        let chunk = &entries[off..end];
        let mut blk = AveBlock::new(level);
        blk.count = chunk.len() as u32;
        let mut asserts = 0u32;
        let want_bloom = if level >= 1 {
            match bloom_attrs {
                None => true,
                Some(allowed) => chunk.iter().any(|ent| allowed.contains(&ent.a)),
            }
        } else {
            false
        };
        let mut bloom_opt = if want_bloom { Some(BlockBloom::empty()) } else { None };
        for (idx, ent) in chunk.iter().enumerate() {
            blk.a[idx] = ent.a;
            blk.key16[idx] = ent.key16;
            blk.e[idx] = ent.e;
            blk.v[idx] = ent.v;
            blk.op[idx] = ent.op;
            if ent.op == OP_ASSERT {
                asserts += 1;
                if let Some(ref mut bm) = bloom_opt {
                    bm.insert_hash(bloom_hash_ak(ent.a, &ent.key16.bytes));
                }
            }
        }
        let first = chunk[0];
        let last = chunk[chunk.len() - 1];
        let meta = AveBlockMeta {
            page_id: 0,
            level,
            count: chunk.len() as u32,
            assert_count: asserts,
            min_a: first.a,
            min_k: first.key16,
            min_e: first.e,
            min_v: first.v,
            max_a: last.a,
            max_k: last.key16,
            max_e: last.e,
            max_v: last.v,
            bloom: bloom_opt,
        };
        staged.push((blk, meta));
        off = end;
    }

    let mut metas = Vec::with_capacity(staged.len());
    if level == 0 {
        for (blk, mut meta) in staged {
            let pid = alloc.alloc_pages(1);
            let page = encode_ave_block(&blk);
            storage.write_page(pid, &page)?;
            cache.put_ave(pid, Arc::new(blk));
            meta.page_id = pid;
            metas.push(meta);
        }
        return Ok(metas);
    }

    let mut idx = 0usize;
    while idx < staged.len() {
        let take = EXTENT_MAX_PAGES.min(staged.len() - idx);
        let base_pid = alloc.alloc_pages(take as u64);
        let mut ext_buf = vec![0u8; take * PAGE_SIZE];
        for j in 0..take {
            let page = encode_ave_block(&staged[idx + j].0);
            ext_buf[j * PAGE_SIZE..(j + 1) * PAGE_SIZE].copy_from_slice(&page);
        }
        storage.write_pages_contiguous(base_pid, &ext_buf)?;
        for j in 0..take {
            let pid = extent_sub_page(base_pid, j, take);
            let zero_k = CollationKey16 { bytes: [0u8; 16] };
            let (blk, mut meta) = std::mem::replace(
                &mut staged[idx + j],
                (
                    AveBlock::new(0),
                    AveBlockMeta {
                        page_id: 0,
                        level: 0,
                        count: 0,
                        assert_count: 0,
                        min_a: 0,
                        min_k: zero_k,
                        min_e: 0,
                        min_v: 0,
                        max_a: 0,
                        max_k: zero_k,
                        max_e: 0,
                        max_v: 0,
                        bloom: None,
                    },
                ),
            );
            meta.page_id = pid;
            cache.put_ave(pid, Arc::new(blk));
            metas.push(meta);
        }
        idx += take;
    }
    Ok(metas)
}

fn read_ave_run_range(
    metas: &[AveBlockMeta],
    a: u32,
    lo_k: &CollationKey16,
    lo_e: u64,
    hi_k: &CollationKey16,
    hi_e: u64,
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<AveEntry>, StorageError> {
    let mut out = Vec::new();
    let ak_bloom = if lo_k.bytes == hi_k.bytes && lo_e == 0 && hi_e == u64::MAX {
        Some(bloom_hash_ak(a, &lo_k.bytes))
    } else {
        None
    };
    let first = metas.partition_point(|m| cmp_ave_key(m.max_a, &m.max_k, m.max_e, m.max_v, a, lo_k, lo_e, 0) < 0);
    for m in &metas[first..] {
        if cmp_ave_key(m.min_a, &m.min_k, m.min_e, m.min_v, a, hi_k, hi_e, u64::MAX) > 0 {
            break;
        }
        if let (Some(h), Some(ref b)) = (ak_bloom, m.bloom) {
            if !b.may_contain_hash(h) {
                continue;
            }
        }
        let blk = cache.get_ave(storage, m.page_id)?;
        let start = blk.lower_bound_ak(a, lo_k, lo_e);
        let n = blk.count as usize;
        for idx in start..n {
            if ave_meta_cmp_lo(blk.a[idx], &blk.key16[idx], blk.e[idx], a, hi_k, hi_e) > 0 {
                break;
            }
            out.push(AveEntry {
                a: blk.a[idx],
                key16: blk.key16[idx],
                e: blk.e[idx],
                v: blk.v[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

fn read_all_ave_blocks(
    metas: &[AveBlockMeta],
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<AveEntry>, StorageError> {
    let mut out = Vec::new();
    for m in metas {
        let blk = cache.get_ave(storage, m.page_id)?;
        for idx in 0..(blk.count as usize) {
            out.push(AveEntry {
                a: blk.a[idx],
                key16: blk.key16[idx],
                e: blk.e[idx],
                v: blk.v[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

impl AveGroove {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.mem.is_empty()
            && self.flushing.as_ref().map_or(true, |fl| fl.is_empty())
            && self.l0.is_empty()
            && self.l1.is_empty()
            && self.l2.is_empty()
    }

    pub fn apply_batch(&mut self, batch: Vec<AveEntry>) {
        self.mem.push_batch(batch, ave_ord, ave_same_key);
    }

    pub fn flush_mem_table_to_l0(
        &mut self,
        mem: &MemTable<AveEntry>,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if mem.is_empty() {
            return Ok(());
        }
        let entries = mem.to_sorted_vec(ave_ord);
        let metas = flush_ave_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn flush_mem(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if self.mem.is_empty() {
            return Ok(());
        }
        let entries = std::mem::take(&mut self.mem).into_sorted_vec(ave_ord);
        let metas = flush_ave_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn maybe_compact(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        self.maybe_compact_selective(alloc, storage, cache, secure_scrub, None)
    }

    pub fn maybe_compact_selective(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
        bloom_attrs: Option<&HashSet<u32>>,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        if self.l0.len() >= L0_COMPACT_TRIGGER {
            let mut runs = Vec::new();
            let l0_runs = std::mem::take(&mut self.l0);
            for run in l0_runs.into_iter().rev() {
                for m in &run {
                    dead_pages.push(m.page_id);
                }
                runs.push(read_all_ave_blocks(&run, storage, cache)?);
            }
            let old_l1 = std::mem::take(&mut self.l1);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_ave_blocks(&old_l1, storage, cache)?);
            let drop_tomb = self.l2.is_empty();
            let merged = merge_ave_runs(runs, drop_tomb);
            self.l1 = flush_ave_entries_selective(&merged, 1, alloc, storage, cache, bloom_attrs)?;
        }
        if self.l1.len() > L1_MAX_BLOCKS {
            let old_l1 = std::mem::take(&mut self.l1);
            let old_l2 = std::mem::take(&mut self.l2);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            for m in &old_l2 {
                dead_pages.push(m.page_id);
            }
            let r1 = read_all_ave_blocks(&old_l1, storage, cache)?;
            let r2 = read_all_ave_blocks(&old_l2, storage, cache)?;
            let merged = merge_ave_runs(vec![r1, r2], true);
            self.l2 = flush_ave_entries_selective(&merged, 2, alloc, storage, cache, bloom_attrs)?;
        }
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn compact_all(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        let mut runs = Vec::new();
        if !self.mem.is_empty() {
            let mem_run = std::mem::take(&mut self.mem).into_sorted_vec(ave_ord);
            runs.push(mem_run);
        }
        let l0_runs = std::mem::take(&mut self.l0);
        for run in l0_runs.into_iter().rev() {
            for m in &run {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_ave_blocks(&run, storage, cache)?);
        }
        let old_l1 = std::mem::take(&mut self.l1);
        for m in &old_l1 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_ave_blocks(&old_l1, storage, cache)?);
        let old_l2 = std::mem::take(&mut self.l2);
        for m in &old_l2 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_ave_blocks(&old_l2, storage, cache)?);
        let merged = merge_ave_runs(runs, true);
        self.l2 = flush_ave_entries(&merged, 2, alloc, storage, cache)?;
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn scan_range(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        lo_e: u64,
        hi_k: &CollationKey16,
        hi_e: u64,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<AveEntry>, StorageError> {
        let mut runs = Vec::new();
        if !self.mem.is_empty() && (a, lo_k.bytes, lo_e, 0u64) <= (a, hi_k.bytes, hi_e, u64::MAX) {
            self.mem.collect_range_runs(
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
                &mut runs,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() && (a, lo_k.bytes, lo_e, 0u64) <= (a, hi_k.bytes, hi_e, u64::MAX) {
                fl.collect_range_runs(
                    |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
                    |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
                    &mut runs,
                );
            }
        }
        for run in self.l0.iter().rev() {
            let r = read_ave_run_range(run, a, lo_k, lo_e, hi_k, hi_e, storage, cache)?;
            if !r.is_empty() {
                runs.push(r);
            }
        }
        let r1 = read_ave_run_range(&self.l1, a, lo_k, lo_e, hi_k, hi_e, storage, cache)?;
        if !r1.is_empty() {
            runs.push(r1);
        }
        let r2 = read_ave_run_range(&self.l2, a, lo_k, lo_e, hi_k, hi_e, storage, cache)?;
        if !r2.is_empty() {
            runs.push(r2);
        }
        Ok(merge_ave_runs(runs, true))
    }

    pub fn scan_attr(
        &self,
        a: u32,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<AveEntry>, StorageError> {
        let lo = CollationKey16 { bytes: [0u8; 16] };
        let hi = CollationKey16 { bytes: [0xFFu8; 16] };
        self.scan_range(a, &lo, 0, &hi, u64::MAX, storage, cache)
    }

    /// Zero-allocation streaming visitor for `[lo..=hi]` live AVE assertions.
    pub fn visit_range_live<F>(
        &self,
        a: u32,
        lo_k: &CollationKey16,
        lo_e: u64,
        hi_k: &CollationKey16,
        hi_e: u64,
        storage: &dyn Storage,
        cache: &BlockCache,
        mut f: F,
    ) -> Result<(), StorageError>
    where
        F: FnMut(u32, CollationKey16, u64, u64) -> bool,
    {
        if (a, lo_k.bytes, lo_e, 0u64) > (a, hi_k.bytes, hi_e, u64::MAX) {
            return Ok(());
        }
        if self.flushing.is_none() && self.l0.is_empty() && self.l1.is_empty() && self.l2.is_empty() {
            self.mem.visit_range_live(
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
                ave_ord,
                ave_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.a, x.key16, x.e, x.v),
            );
            return Ok(());
        }
        let has_mem = self.mem.has_range(
            |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
            |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
        );
        let has_fl = self.flushing.as_ref().map_or(false, |fl| {
            fl.has_range(
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
            )
        });
        let ak_bloom = if lo_k.bytes == hi_k.bytes && lo_e == 0 && hi_e == u64::MAX {
            Some(bloom_hash_ak(a, &lo_k.bytes))
        } else {
            None
        };
        let has_l0 = self.l0.iter().any(|run| ave_run_overlaps(run, a, lo_k, lo_e, hi_k, hi_e));
        let has_l1 = ave_run_overlaps_bloom(&self.l1, a, lo_k, lo_e, hi_k, hi_e, ak_bloom);
        let has_l2 = ave_run_overlaps_bloom(&self.l2, a, lo_k, lo_e, hi_k, hi_e, ak_bloom);

        if has_mem && !has_fl && !has_l0 && !has_l1 && !has_l2 {
            self.mem.visit_range_live(
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, lo_e, 0) < 0,
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, hi_e, u64::MAX) <= 0,
                ave_ord,
                ave_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.a, x.key16, x.e, x.v),
            );
            return Ok(());
        }
        if !has_mem && !has_fl && !has_l0 && !has_l1 {
            if !has_l2 {
                return Ok(());
            }
            let first = self
                .l2
                .partition_point(|m| cmp_ave_key(m.max_a, &m.max_k, m.max_e, m.max_v, a, lo_k, lo_e, 0) < 0);
            for m in &self.l2[first..] {
                if cmp_ave_key(m.min_a, &m.min_k, m.min_e, m.min_v, a, hi_k, hi_e, u64::MAX) > 0 {
                    break;
                }
                if let (Some(h), Some(ref b)) = (ak_bloom, m.bloom) {
                    if !b.may_contain_hash(h) {
                        continue;
                    }
                }
                let blk = cache.get_ave(storage, m.page_id)?;
                let start = blk.lower_bound_ak(a, lo_k, lo_e);
                let n = blk.count as usize;
                for idx in start..n {
                    let ba = blk.a[idx];
                    let bk = blk.key16[idx];
                    let be = blk.e[idx];
                    let bv = blk.v[idx];
                    if cmp_ave_key(ba, &bk, be, bv, a, hi_k, hi_e, u64::MAX) > 0 {
                        return Ok(());
                    }
                    if blk.op[idx] == OP_ASSERT && !f(ba, bk, be, bv) {
                        return Ok(());
                    }
                }
            }
            return Ok(());
        }

        let merged = self.scan_range(a, lo_k, lo_e, hi_k, hi_e, storage, cache)?;
        for ent in merged {
            if !f(ent.a, ent.key16, ent.e, ent.v) {
                break;
            }
        }
        Ok(())
    }

    pub fn visit_attr_live<F>(
        &self,
        a: u32,
        storage: &dyn Storage,
        cache: &BlockCache,
        f: F,
    ) -> Result<(), StorageError>
    where
        F: FnMut(u32, CollationKey16, u64, u64) -> bool,
    {
        let lo = CollationKey16 { bytes: [0u8; 16] };
        let hi = CollationKey16 { bytes: [0xFFu8; 16] };
        self.visit_range_live(a, &lo, 0, &hi, u64::MAX, storage, cache, f)
    }

    pub fn estimate_range(&self, a: u32, lo_k: &CollationKey16, hi_k: &CollationKey16) -> u64 {
        let mut est = 0u64;
        if !self.mem.is_empty() && lo_k.bytes <= hi_k.bytes {
            est += self.mem.count_range_capped(
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, 0, 0) < 0,
                |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, u64::MAX, u64::MAX) <= 0,
                usize::MAX,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() && lo_k.bytes <= hi_k.bytes {
                est += fl.count_range_capped(
                    |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, lo_k, 0, 0) < 0,
                    |x| cmp_ave_key(x.a, &x.key16, x.e, x.v, a, hi_k, u64::MAX, u64::MAX) <= 0,
                    usize::MAX,
                );
            }
        }
        for run in &self.l0 {
            for m in run {
                if !(cmp_ave_key(m.max_a, &m.max_k, m.max_e, m.max_v, a, lo_k, 0, 0) < 0
                    || cmp_ave_key(m.min_a, &m.min_k, m.min_e, m.min_v, a, hi_k, u64::MAX, u64::MAX) > 0)
                {
                    est += (m.assert_count as u64).max(1);
                }
            }
        }
        for metas in [&self.l1, &self.l2] {
            let idx = metas.partition_point(|m| cmp_ave_key(m.max_a, &m.max_k, m.max_e, m.max_v, a, lo_k, 0, 0) < 0);
            for m in metas[idx..].iter() {
                if cmp_ave_key(m.min_a, &m.min_k, m.min_e, m.min_v, a, hi_k, u64::MAX, u64::MAX) > 0 {
                    break;
                }
                est += (m.assert_count as u64).max(1);
            }
        }
        est
    }
}

// ============================================================================
// VaeGroove (Reverse References: v_ref -> a -> e)
// ============================================================================

#[derive(Clone, Default)]
pub struct VaeGroove {
    pub mem: MemTable<VaeEntry>,
    pub flushing: Option<Arc<MemTable<VaeEntry>>>,
    pub l0: Vec<Vec<VaeBlockMeta>>,
    pub l1: Vec<VaeBlockMeta>,
    pub l2: Vec<VaeBlockMeta>,
}

fn vae_ord(x: &VaeEntry, y: &VaeEntry) -> std::cmp::Ordering {
    match cmp_vae_key(x.v_ref, x.a, x.e, y.v_ref, y.a, y.e) {
        -1 => std::cmp::Ordering::Less,
        0 => std::cmp::Ordering::Equal,
        _ => std::cmp::Ordering::Greater,
    }
}

#[inline]
fn vae_same_key(x: &VaeEntry, y: &VaeEntry) -> bool {
    x.v_ref == y.v_ref && x.a == y.a && x.e == y.e
}

fn merge_vae_runs(mut runs: Vec<Vec<VaeEntry>>, drop_tombstones: bool) -> Vec<VaeEntry> {
    if runs.is_empty() {
        return Vec::new();
    }
    if runs.len() == 1 {
        let mut r = runs.pop().unwrap();
        if drop_tombstones {
            r.retain(|x| x.op != OP_RETRACT);
        }
        return r;
    }
    let total: usize = runs.iter().map(|r| r.len()).sum();
    let mut tagged: Vec<(VaeEntry, usize)> = Vec::with_capacity(total);
    for (pri, run) in runs.into_iter().enumerate() {
        for ent in run {
            tagged.push((ent, pri));
        }
    }
    tagged.sort_by(|(xa, pa), (xb, pb)| vae_ord(xa, xb).then_with(|| pa.cmp(pb)));
    let mut out = Vec::with_capacity(tagged.len());
    let mut i = 0;
    while i < tagged.len() {
        let ent = tagged[i].0;
        let mut j = i + 1;
        while j < tagged.len() && vae_ord(&tagged[j].0, &ent) == std::cmp::Ordering::Equal {
            j += 1;
        }
        if !(drop_tombstones && ent.op == OP_RETRACT) {
            out.push(ent);
        }
        i = j;
    }
    out
}

fn flush_vae_entries(
    entries: &[VaeEntry],
    level: u8,
    alloc: &mut PageAlloc,
    storage: &mut dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<VaeBlockMeta>, StorageError> {
    let mut staged: Vec<(VaeBlock, VaeBlockMeta)> =
        Vec::with_capacity((entries.len() + CAP_VAE - 1) / CAP_VAE);
    let mut off = 0usize;
    while off < entries.len() {
        let end = (off + CAP_VAE).min(entries.len());
        let chunk = &entries[off..end];
        let mut blk = VaeBlock::new(level);
        blk.count = chunk.len() as u32;
        let mut asserts = 0u32;
        for (idx, ent) in chunk.iter().enumerate() {
            blk.v_ref[idx] = ent.v_ref;
            blk.a[idx] = ent.a;
            blk.e[idx] = ent.e;
            blk.op[idx] = ent.op;
            if ent.op == OP_ASSERT {
                asserts += 1;
            }
        }
        let first = chunk[0];
        let last = chunk[chunk.len() - 1];
        let meta = VaeBlockMeta {
            page_id: 0,
            level,
            count: chunk.len() as u32,
            assert_count: asserts,
            min_vr: first.v_ref,
            min_a: first.a,
            min_e: first.e,
            max_vr: last.v_ref,
            max_a: last.a,
            max_e: last.e,
        };
        staged.push((blk, meta));
        off = end;
    }

    let mut metas = Vec::with_capacity(staged.len());
    if level == 0 {
        for (blk, mut meta) in staged {
            let pid = alloc.alloc_pages(1);
            let page = encode_vae_block(&blk);
            storage.write_page(pid, &page)?;
            cache.put_vae(pid, Arc::new(blk));
            meta.page_id = pid;
            metas.push(meta);
        }
        return Ok(metas);
    }

    let mut idx = 0usize;
    while idx < staged.len() {
        let take = EXTENT_MAX_PAGES.min(staged.len() - idx);
        let base_pid = alloc.alloc_pages(take as u64);
        let mut ext_buf = vec![0u8; take * PAGE_SIZE];
        for j in 0..take {
            let page = encode_vae_block(&staged[idx + j].0);
            ext_buf[j * PAGE_SIZE..(j + 1) * PAGE_SIZE].copy_from_slice(&page);
        }
        storage.write_pages_contiguous(base_pid, &ext_buf)?;
        for j in 0..take {
            let pid = extent_sub_page(base_pid, j, take);
            let (blk, mut meta) = std::mem::replace(
                &mut staged[idx + j],
                (
                    VaeBlock::new(0),
                    VaeBlockMeta {
                        page_id: 0,
                        level: 0,
                        count: 0,
                        assert_count: 0,
                        min_vr: 0,
                        min_a: 0,
                        min_e: 0,
                        max_vr: 0,
                        max_a: 0,
                        max_e: 0,
                    },
                ),
            );
            meta.page_id = pid;
            cache.put_vae(pid, Arc::new(blk));
            metas.push(meta);
        }
        idx += take;
    }
    Ok(metas)
}

fn read_vae_run_range(
    metas: &[VaeBlockMeta],
    vr_lo: u64,
    a_lo: u32,
    e_lo: u64,
    vr_hi: u64,
    a_hi: u32,
    e_hi: u64,
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<VaeEntry>, StorageError> {
    let mut out = Vec::new();
    let first = metas.partition_point(|m| cmp_vae_key(m.max_vr, m.max_a, m.max_e, vr_lo, a_lo, e_lo) < 0);
    for m in &metas[first..] {
        if cmp_vae_key(m.min_vr, m.min_a, m.min_e, vr_hi, a_hi, e_hi) > 0 {
            break;
        }
        let blk = cache.get_vae(storage, m.page_id)?;
        let start = blk.lower_bound(vr_lo, a_lo, e_lo);
        let n = blk.count as usize;
        for idx in start..n {
            if cmp_vae_key(blk.v_ref[idx], blk.a[idx], blk.e[idx], vr_hi, a_hi, e_hi) > 0 {
                break;
            }
            out.push(VaeEntry {
                v_ref: blk.v_ref[idx],
                a: blk.a[idx],
                e: blk.e[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

fn read_all_vae_blocks(
    metas: &[VaeBlockMeta],
    storage: &dyn Storage,
    cache: &BlockCache,
) -> Result<Vec<VaeEntry>, StorageError> {
    let mut out = Vec::new();
    for m in metas {
        let blk = cache.get_vae(storage, m.page_id)?;
        for idx in 0..(blk.count as usize) {
            out.push(VaeEntry {
                v_ref: blk.v_ref[idx],
                a: blk.a[idx],
                e: blk.e[idx],
                op: blk.op[idx],
            });
        }
    }
    Ok(out)
}

impl VaeGroove {
    pub fn apply_batch(&mut self, batch: Vec<VaeEntry>) {
        self.mem.push_batch(batch, vae_ord, vae_same_key);
    }

    pub fn flush_mem_table_to_l0(
        &mut self,
        mem: &MemTable<VaeEntry>,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if mem.is_empty() {
            return Ok(());
        }
        let entries = mem.to_sorted_vec(vae_ord);
        let metas = flush_vae_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn flush_mem(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
    ) -> Result<(), StorageError> {
        if self.mem.is_empty() {
            return Ok(());
        }
        let entries = std::mem::take(&mut self.mem).into_sorted_vec(vae_ord);
        let metas = flush_vae_entries(&entries, 0, alloc, storage, cache)?;
        if !metas.is_empty() {
            self.l0.push(metas);
        }
        Ok(())
    }

    pub fn maybe_compact(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        if self.l0.len() >= L0_COMPACT_TRIGGER {
            let mut runs = Vec::new();
            let l0_runs = std::mem::take(&mut self.l0);
            for run in l0_runs.into_iter().rev() {
                for m in &run {
                    dead_pages.push(m.page_id);
                }
                runs.push(read_all_vae_blocks(&run, storage, cache)?);
            }
            let old_l1 = std::mem::take(&mut self.l1);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_vae_blocks(&old_l1, storage, cache)?);
            let drop_tomb = self.l2.is_empty();
            let merged = merge_vae_runs(runs, drop_tomb);
            self.l1 = flush_vae_entries(&merged, 1, alloc, storage, cache)?;
        }
        if self.l1.len() > L1_MAX_BLOCKS {
            let old_l1 = std::mem::take(&mut self.l1);
            let old_l2 = std::mem::take(&mut self.l2);
            for m in &old_l1 {
                dead_pages.push(m.page_id);
            }
            for m in &old_l2 {
                dead_pages.push(m.page_id);
            }
            let r1 = read_all_vae_blocks(&old_l1, storage, cache)?;
            let r2 = read_all_vae_blocks(&old_l2, storage, cache)?;
            let merged = merge_vae_runs(vec![r1, r2], true);
            self.l2 = flush_vae_entries(&merged, 2, alloc, storage, cache)?;
        }
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn compact_all(
        &mut self,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
        cache: &BlockCache,
        secure_scrub: bool,
    ) -> Result<Vec<u64>, StorageError> {
        let mut dead_pages = Vec::new();
        let mut runs = Vec::new();
        if !self.mem.is_empty() {
            let mem_run = std::mem::take(&mut self.mem).into_sorted_vec(vae_ord);
            runs.push(mem_run);
        }
        let l0_runs = std::mem::take(&mut self.l0);
        for run in l0_runs.into_iter().rev() {
            for m in &run {
                dead_pages.push(m.page_id);
            }
            runs.push(read_all_vae_blocks(&run, storage, cache)?);
        }
        let old_l1 = std::mem::take(&mut self.l1);
        for m in &old_l1 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_vae_blocks(&old_l1, storage, cache)?);
        let old_l2 = std::mem::take(&mut self.l2);
        for m in &old_l2 {
            dead_pages.push(m.page_id);
        }
        runs.push(read_all_vae_blocks(&old_l2, storage, cache)?);
        let merged = merge_vae_runs(runs, true);
        self.l2 = flush_vae_entries(&merged, 2, alloc, storage, cache)?;
        if !dead_pages.is_empty() {
            cache.evict_pages(&dead_pages);
            if secure_scrub {
                for &p in &dead_pages {
                    storage.secure_wipe_pages(p, 1)?;
                }
            }
        }
        Ok(dead_pages)
    }

    pub fn scan_ref(
        &self,
        v_ref: u64,
        a_opt: Option<u32>,
        storage: &dyn Storage,
        cache: &BlockCache,
    ) -> Result<Vec<VaeEntry>, StorageError> {
        let (a_lo, a_hi) = match a_opt {
            Some(a) => (a, a),
            None => (0, u32::MAX),
        };
        let mut runs = Vec::new();
        if !self.mem.is_empty() && a_lo <= a_hi {
            self.mem.collect_range_runs(
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                &mut runs,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() && a_lo <= a_hi {
                fl.collect_range_runs(
                    |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                    |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                    &mut runs,
                );
            }
        }
        for run in self.l0.iter().rev() {
            let r = read_vae_run_range(run, v_ref, a_lo, 0, v_ref, a_hi, u64::MAX, storage, cache)?;
            if !r.is_empty() {
                runs.push(r);
            }
        }
        let r1 = read_vae_run_range(&self.l1, v_ref, a_lo, 0, v_ref, a_hi, u64::MAX, storage, cache)?;
        if !r1.is_empty() {
            runs.push(r1);
        }
        let r2 = read_vae_run_range(&self.l2, v_ref, a_lo, 0, v_ref, a_hi, u64::MAX, storage, cache)?;
        if !r2.is_empty() {
            runs.push(r2);
        }
        Ok(merge_vae_runs(runs, true))
    }

    pub fn visit_ref_live<F>(
        &self,
        v_ref: u64,
        a_opt: Option<u32>,
        storage: &dyn Storage,
        cache: &BlockCache,
        mut f: F,
    ) -> Result<(), StorageError>
    where
        F: FnMut(u64, u32, u64) -> bool,
    {
        let (a_lo, a_hi) = match a_opt {
            Some(a) => (a, a),
            None => (0, u32::MAX),
        };
        if a_lo > a_hi {
            return Ok(());
        }
        if self.flushing.is_none() && self.l0.is_empty() && self.l1.is_empty() && self.l2.is_empty() {
            self.mem.visit_range_live(
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                vae_ord,
                vae_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.v_ref, x.a, x.e),
            );
            return Ok(());
        }
        let has_mem = self.mem.has_range(
            |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
            |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
        );
        let has_fl = self.flushing.as_ref().map_or(false, |fl| {
            fl.has_range(
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
            )
        });
        let has_l0 = self.l0.iter().any(|run| vae_run_overlaps(run, v_ref, a_lo, 0, a_hi, u64::MAX));
        let has_l1 = vae_run_overlaps(&self.l1, v_ref, a_lo, 0, a_hi, u64::MAX);
        let has_l2 = vae_run_overlaps(&self.l2, v_ref, a_lo, 0, a_hi, u64::MAX);

        if has_mem && !has_fl && !has_l0 && !has_l1 && !has_l2 {
            self.mem.visit_range_live(
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                vae_ord,
                vae_same_key,
                |x| x.op == OP_ASSERT,
                |x| f(x.v_ref, x.a, x.e),
            );
            return Ok(());
        }
        if !has_mem && !has_fl && !has_l0 && !has_l1 {
            if !has_l2 {
                return Ok(());
            }
            let first = self
                .l2
                .partition_point(|m| cmp_vae_key(m.max_vr, m.max_a, m.max_e, v_ref, a_lo, 0) < 0);
            for m in &self.l2[first..] {
                if cmp_vae_key(m.min_vr, m.min_a, m.min_e, v_ref, a_hi, u64::MAX) > 0 {
                    break;
                }
                let blk = cache.get_vae(storage, m.page_id)?;
                let start = blk.lower_bound(v_ref, a_lo, 0);
                let n = blk.count as usize;
                for idx in start..n {
                    let bvr = blk.v_ref[idx];
                    let ba = blk.a[idx];
                    let be = blk.e[idx];
                    if cmp_vae_key(bvr, ba, be, v_ref, a_hi, u64::MAX) > 0 {
                        return Ok(());
                    }
                    if blk.op[idx] == OP_ASSERT && !f(bvr, ba, be) {
                        return Ok(());
                    }
                }
            }
            return Ok(());
        }

        for ent in self.scan_ref(v_ref, a_opt, storage, cache)? {
            if !f(ent.v_ref, ent.a, ent.e) {
                break;
            }
        }
        Ok(())
    }

    pub fn estimate_ref(&self, v_ref: u64, a_opt: Option<u32>) -> u64 {
        let (a_lo, a_hi) = match a_opt {
            Some(a) => (a, a),
            None => (0, u32::MAX),
        };
        let mut est = 0u64;
        if !self.mem.is_empty() && a_lo <= a_hi {
            est += self.mem.count_range_capped(
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                64,
            );
        }
        if let Some(ref fl) = self.flushing {
            if !fl.is_empty() && a_lo <= a_hi {
                est += fl.count_range_capped(
                    |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_lo, 0) < 0,
                    |x| cmp_vae_key(x.v_ref, x.a, x.e, v_ref, a_hi, u64::MAX) <= 0,
                    64,
                );
            }
        }
        for run in &self.l0 {
            for m in run {
                if !(cmp_vae_key(m.max_vr, m.max_a, m.max_e, v_ref, a_lo, 0) < 0
                    || cmp_vae_key(m.min_vr, m.min_a, m.min_e, v_ref, a_hi, u64::MAX) > 0)
                {
                    est += (m.assert_count as u64).min(16).max(1);
                }
            }
        }
        for metas in [&self.l1, &self.l2] {
            let idx = metas.partition_point(|m| cmp_vae_key(m.max_vr, m.max_a, m.max_e, v_ref, a_lo, 0) < 0);
            for m in metas[idx..].iter() {
                if cmp_vae_key(m.min_vr, m.min_a, m.min_e, v_ref, a_hi, u64::MAX) > 0 {
                    break;
                }
                est += (m.assert_count as u64).min(16).max(1);
            }
        }
        est
    }
}

// ============================================================================
// Manifest (EAV + AVE + VAE block directory serialization)
// ============================================================================

// ============================================================================
// Columnar Segments, Time-Series Epochs, Wide Groups, & Roaring Index (M4.2)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnarSegmentMeta {
    pub aid: u32,
    pub count: u32,
    pub min_e: u64,
    pub max_e: u64,
    pub min_k: CollationKey16,
    pub max_k: CollationKey16,
    pub min_i64: i64,
    pub max_i64: i64,
    pub has_i64_bounds: bool,
    pub page_id: u64,
    pub byte_len: u32,
    pub raw_bytes: u32,
    pub codec_e: u8,
    pub codec_v: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TimeEpochMeta {
    pub epoch_id: u64,
    pub min_ts: u64,
    pub max_ts: u64,
    pub min_e: u64,
    pub max_e: u64,
    pub row_count: u64,
    pub col_page_id: u64,
    pub col_byte_len: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideGroupSchema {
    pub group_id: u32,
    pub name: String,
    pub attr_ids: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WideChunkMeta {
    pub group_id: u32,
    pub row_count: u32,
    pub min_e: u64,
    pub max_e: u64,
    pub page_id: u64,
    pub byte_len: u32,
}

#[derive(Clone, Default)]
pub struct RoaringAttrEntry {
    pub by_key: HashMap<[u8; 16], (RoaringBitmap, bool)>,
    pub overflow_eids: bool,
}

#[derive(Clone, Default)]
pub struct RoaringAttrIndex {
    pub attrs: HashMap<u32, RoaringAttrEntry>,
}

impl RoaringAttrIndex {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.attrs.is_empty()
    }

    #[inline]
    pub fn lookup_exact(&self, aid: u32, key16: &[u8; 16]) -> Option<&RoaringBitmap> {
        let entry = self.attrs.get(&aid)?;
        if entry.overflow_eids {
            return None;
        }
        let (bm, exact) = entry.by_key.get(key16)?;
        if *exact {
            Some(bm)
        } else {
            None
        }
    }

    pub fn apply_delta(&mut self, e: u64, aid: u32, key16: [u8; 16], key16_exact: bool, op: u8) {
        let Some(entry) = self.attrs.get_mut(&aid) else {
            return;
        };
        if e > u32::MAX as u64 {
            entry.overflow_eids = true;
            return;
        }
        let e32 = e as u32;
        if op == OP_ASSERT {
            let slot = entry.by_key.entry(key16).or_insert_with(|| (RoaringBitmap::new(), key16_exact));
            slot.0.insert(e32);
            if !key16_exact {
                slot.1 = false;
            }
        } else if op == OP_RETRACT {
            if let Some(slot) = entry.by_key.get_mut(&key16) {
                slot.0.remove(e32);
            }
        }
    }
}

pub fn encode_columnar_segment(e_vals: &[u64], v_vals: &[u64]) -> (Vec<u8>, u8, u8) {
    debug_assert_eq!(e_vals.len(), v_vals.len());
    let ce = encode_best_u64(e_vals);
    let cv = encode_best_u64(v_vals);
    let codec_e = ce.first().copied().unwrap_or(0);
    let codec_v = cv.first().copied().unwrap_or(0);
    let mut out = Vec::with_capacity(16 + ce.len() + cv.len() + 32);
    out.extend_from_slice(b"SLCOL1");
    out.push(codec_e);
    out.push(codec_v);
    out.extend_from_slice(&(ce.len() as u32).to_le_bytes());
    out.extend_from_slice(&ce);
    out.extend_from_slice(&(cv.len() as u32).to_le_bytes());
    out.extend_from_slice(&cv);
    let digest = strata::hash::blake3_hash(&out);
    out.extend_from_slice(&digest);
    (out, codec_e, codec_v)
}

pub fn decode_columnar_segment(src: &[u8]) -> Option<(Vec<u64>, Vec<u64>)> {
    if src.len() < 48 {
        return None;
    }
    let payload = &src[..src.len() - 32];
    if &payload[0..6] != b"SLCOL1" {
        return None;
    }
    let digest = strata::hash::blake3_hash(payload);
    if digest != src[src.len() - 32..] {
        return None;
    }
    let mut off = 8usize;
    if off + 4 > payload.len() {
        return None;
    }
    let e_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
    off += 4;
    if off + e_len + 4 > payload.len() {
        return None;
    }
    let e_col = decode_column_u64(&payload[off..off + e_len])?;
    off += e_len;
    let v_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
    off += 4;
    if off + v_len != payload.len() {
        return None;
    }
    let v_col = decode_column_u64(&payload[off..off + v_len])?;
    if e_col.len() != v_col.len() {
        return None;
    }
    Some((e_col, v_col))
}

pub fn encode_wide_chunk(cols: &[Vec<u64>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"SLWID1");
    out.extend_from_slice(&(cols.len() as u32).to_le_bytes());
    for col in cols {
        let enc = encode_best_u64(col);
        out.extend_from_slice(&(enc.len() as u32).to_le_bytes());
        out.extend_from_slice(&enc);
    }
    let digest = strata::hash::blake3_hash(&out);
    out.extend_from_slice(&digest);
    out
}

pub fn decode_wide_chunk(src: &[u8], expected_cols: usize) -> Option<Vec<Vec<u64>>> {
    if src.len() < 42 {
        return None;
    }
    let payload = &src[..src.len() - 32];
    if &payload[0..6] != b"SLWID1" {
        return None;
    }
    let digest = strata::hash::blake3_hash(payload);
    if digest != src[src.len() - 32..] {
        return None;
    }
    let n_cols = u32::from_le_bytes(payload[6..10].try_into().ok()?) as usize;
    if n_cols != expected_cols {
        return None;
    }
    let mut off = 10usize;
    let mut out = Vec::with_capacity(n_cols);
    let mut expected_rows: Option<usize> = None;
    for _ in 0..n_cols {
        if off + 4 > payload.len() {
            return None;
        }
        let clen = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
        off += 4;
        if off + clen > payload.len() {
            return None;
        }
        let col = decode_column_u64(&payload[off..off + clen])?;
        if let Some(er) = expected_rows {
            if col.len() != er {
                return None;
            }
        } else {
            expected_rows = Some(col.len());
        }
        out.push(col);
        off += clen;
    }
    if off != payload.len() {
        return None;
    }
    Some(out)
}

#[derive(Clone, Default)]
pub struct Manifest {
    pub eav: EavGroove,
    pub ave: AveGroove,
    pub vae: VaeGroove,
    pub arena_chunks: Vec<ArenaChunkMeta>,
    pub free_extents: Vec<(u64, u64)>,
    pub quarantine_extents: Vec<(u64, u64)>,
    pub columnar_segments: Vec<ColumnarSegmentMeta>,
    pub ts_attr: Option<u32>,
    pub ts_epoch_width: u64,
    pub ts_epochs: Vec<TimeEpochMeta>,
    pub wide_groups: Vec<WideGroupSchema>,
    pub wide_chunks: Vec<WideChunkMeta>,
    pub sketches: BTreeMap<u32, AttrSketch>,
    pub blobs: BlobCatalog,
    pub long_keys: LongKeyIndex,
    pub auto_demoted_ave: BTreeSet<u32>,
    pub columnar_seq: u64,
}

fn push_bloom(out: &mut Vec<u8>, b: Option<BlockBloom>) {
    match b {
        None => out.push(0),
        Some(bm) => {
            out.push(1);
            for w in bm.words {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
    }
}

fn read_bloom(data: &[u8], off: &mut usize) -> Option<Option<BlockBloom>> {
    if *off >= data.len() {
        return None;
    }
    let flag = data[*off];
    *off += 1;
    if flag == 0 {
        return Some(None);
    }
    if flag != 1 || *off + 64 > data.len() {
        return None;
    }
    let mut words = [0u64; 8];
    for w in &mut words {
        *w = u64::from_le_bytes(data[*off..*off + 8].try_into().ok()?);
        *off += 8;
    }
    Some(Some(BlockBloom { words }))
}

fn push_eav_meta(out: &mut Vec<u8>, m: &EavBlockMeta) {
    out.extend_from_slice(&m.page_id.to_le_bytes());
    out.push(m.level);
    out.extend_from_slice(&m.count.to_le_bytes());
    out.extend_from_slice(&m.assert_count.to_le_bytes());
    out.extend_from_slice(&m.min_e.to_le_bytes());
    out.extend_from_slice(&m.min_a.to_le_bytes());
    out.extend_from_slice(&m.min_v.to_le_bytes());
    out.extend_from_slice(&m.max_e.to_le_bytes());
    out.extend_from_slice(&m.max_a.to_le_bytes());
    out.extend_from_slice(&m.max_v.to_le_bytes());
    push_bloom(out, m.bloom);
}

fn read_eav_meta(data: &[u8], off: &mut usize) -> Option<EavBlockMeta> {
    if *off + 57 > data.len() { return None; }
    let d = &data[*off..*off + 57];
    *off += 57;
    let bloom = read_bloom(data, off)?;
    Some(EavBlockMeta {
        page_id: u64::from_le_bytes(d[0..8].try_into().ok()?),
        level: d[8],
        count: u32::from_le_bytes(d[9..13].try_into().ok()?),
        assert_count: u32::from_le_bytes(d[13..17].try_into().ok()?),
        min_e: u64::from_le_bytes(d[17..25].try_into().ok()?),
        min_a: u32::from_le_bytes(d[25..29].try_into().ok()?),
        min_v: u64::from_le_bytes(d[29..37].try_into().ok()?),
        max_e: u64::from_le_bytes(d[37..45].try_into().ok()?),
        max_a: u32::from_le_bytes(d[45..49].try_into().ok()?),
        max_v: u64::from_le_bytes(d[49..57].try_into().ok()?),
        bloom,
    })
}

fn push_ave_meta(out: &mut Vec<u8>, m: &AveBlockMeta) {
    out.extend_from_slice(&m.page_id.to_le_bytes());
    out.push(m.level);
    out.extend_from_slice(&m.count.to_le_bytes());
    out.extend_from_slice(&m.assert_count.to_le_bytes());
    out.extend_from_slice(&m.min_a.to_le_bytes());
    out.extend_from_slice(&m.min_k.bytes);
    out.extend_from_slice(&m.min_e.to_le_bytes());
    out.extend_from_slice(&m.min_v.to_le_bytes());
    out.extend_from_slice(&m.max_a.to_le_bytes());
    out.extend_from_slice(&m.max_k.bytes);
    out.extend_from_slice(&m.max_e.to_le_bytes());
    out.extend_from_slice(&m.max_v.to_le_bytes());
    push_bloom(out, m.bloom);
}

fn read_ave_meta(data: &[u8], off: &mut usize) -> Option<AveBlockMeta> {
    if *off + 89 > data.len() { return None; }
    let d = &data[*off..*off + 89];
    *off += 89;
    let mut min_k = [0u8; 16];
    let mut max_k = [0u8; 16];
    min_k.copy_from_slice(&d[21..37]);
    max_k.copy_from_slice(&d[57..73]);
    let bloom = read_bloom(data, off)?;
    Some(AveBlockMeta {
        page_id: u64::from_le_bytes(d[0..8].try_into().ok()?),
        level: d[8],
        count: u32::from_le_bytes(d[9..13].try_into().ok()?),
        assert_count: u32::from_le_bytes(d[13..17].try_into().ok()?),
        min_a: u32::from_le_bytes(d[17..21].try_into().ok()?),
        min_k: CollationKey16 { bytes: min_k },
        min_e: u64::from_le_bytes(d[37..45].try_into().ok()?),
        min_v: u64::from_le_bytes(d[45..53].try_into().ok()?),
        max_a: u32::from_le_bytes(d[53..57].try_into().ok()?),
        max_k: CollationKey16 { bytes: max_k },
        max_e: u64::from_le_bytes(d[73..81].try_into().ok()?),
        max_v: u64::from_le_bytes(d[81..89].try_into().ok()?),
        bloom,
    })
}

fn push_vae_meta(out: &mut Vec<u8>, m: &VaeBlockMeta) {
    out.extend_from_slice(&m.page_id.to_le_bytes());
    out.push(m.level);
    out.extend_from_slice(&m.count.to_le_bytes());
    out.extend_from_slice(&m.assert_count.to_le_bytes());
    out.extend_from_slice(&m.min_vr.to_le_bytes());
    out.extend_from_slice(&m.min_a.to_le_bytes());
    out.extend_from_slice(&m.min_e.to_le_bytes());
    out.extend_from_slice(&m.max_vr.to_le_bytes());
    out.extend_from_slice(&m.max_a.to_le_bytes());
    out.extend_from_slice(&m.max_e.to_le_bytes());
}

fn read_vae_meta(data: &[u8], off: &mut usize) -> Option<VaeBlockMeta> {
    if *off + 57 > data.len() { return None; }
    let d = &data[*off..*off + 57];
    *off += 57;
    Some(VaeBlockMeta {
        page_id: u64::from_le_bytes(d[0..8].try_into().ok()?),
        level: d[8],
        count: u32::from_le_bytes(d[9..13].try_into().ok()?),
        assert_count: u32::from_le_bytes(d[13..17].try_into().ok()?),
        min_vr: u64::from_le_bytes(d[17..25].try_into().ok()?),
        min_a: u32::from_le_bytes(d[25..29].try_into().ok()?),
        min_e: u64::from_le_bytes(d[29..37].try_into().ok()?),
        max_vr: u64::from_le_bytes(d[37..45].try_into().ok()?),
        max_a: u32::from_le_bytes(d[45..49].try_into().ok()?),
        max_e: u64::from_le_bytes(d[49..57].try_into().ok()?),
    })
}

impl Manifest {
    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        // EAV
        out.extend_from_slice(&(self.eav.l0.len() as u32).to_le_bytes());
        for run in &self.eav.l0 {
            out.extend_from_slice(&(run.len() as u32).to_le_bytes());
            for m in run { push_eav_meta(&mut out, m); }
        }
        out.extend_from_slice(&(self.eav.l1.len() as u32).to_le_bytes());
        for m in &self.eav.l1 { push_eav_meta(&mut out, m); }
        out.extend_from_slice(&(self.eav.l2.len() as u32).to_le_bytes());
        for m in &self.eav.l2 { push_eav_meta(&mut out, m); }
        // AVE
        out.extend_from_slice(&(self.ave.l0.len() as u32).to_le_bytes());
        for run in &self.ave.l0 {
            out.extend_from_slice(&(run.len() as u32).to_le_bytes());
            for m in run { push_ave_meta(&mut out, m); }
        }
        out.extend_from_slice(&(self.ave.l1.len() as u32).to_le_bytes());
        for m in &self.ave.l1 { push_ave_meta(&mut out, m); }
        out.extend_from_slice(&(self.ave.l2.len() as u32).to_le_bytes());
        for m in &self.ave.l2 { push_ave_meta(&mut out, m); }
        // VAE
        out.extend_from_slice(&(self.vae.l0.len() as u32).to_le_bytes());
        for run in &self.vae.l0 {
            out.extend_from_slice(&(run.len() as u32).to_le_bytes());
            for m in run { push_vae_meta(&mut out, m); }
        }
        out.extend_from_slice(&(self.vae.l1.len() as u32).to_le_bytes());
        for m in &self.vae.l1 { push_vae_meta(&mut out, m); }
        out.extend_from_slice(&(self.vae.l2.len() as u32).to_le_bytes());
        for m in &self.vae.l2 { push_vae_meta(&mut out, m); }
        // Arena chunks + Free extents + Quarantine extents
        out.extend_from_slice(&(self.arena_chunks.len() as u32).to_le_bytes());
        for c in &self.arena_chunks {
            out.extend_from_slice(&c.page_id.to_le_bytes());
            out.extend_from_slice(&c.byte_len.to_le_bytes());
            out.extend_from_slice(&c.word_start.to_le_bytes());
            out.extend_from_slice(&c.word_count.to_le_bytes());
        }
        out.extend_from_slice(&(self.free_extents.len() as u32).to_le_bytes());
        for &(s, l) in &self.free_extents {
            out.extend_from_slice(&s.to_le_bytes());
            out.extend_from_slice(&l.to_le_bytes());
        }
        out.extend_from_slice(&(self.quarantine_extents.len() as u32).to_le_bytes());
        for &(s, l) in &self.quarantine_extents {
            out.extend_from_slice(&s.to_le_bytes());
            out.extend_from_slice(&l.to_le_bytes());
        }
        // M4.2 tail: Columnar segments, Time epochs, Wide groups & chunks
        out.extend_from_slice(&(self.columnar_segments.len() as u32).to_le_bytes());
        for seg in &self.columnar_segments {
            out.extend_from_slice(&seg.aid.to_le_bytes());
            out.extend_from_slice(&seg.count.to_le_bytes());
            out.extend_from_slice(&seg.min_e.to_le_bytes());
            out.extend_from_slice(&seg.max_e.to_le_bytes());
            out.extend_from_slice(&seg.min_k.bytes);
            out.extend_from_slice(&seg.max_k.bytes);
            out.extend_from_slice(&seg.min_i64.to_le_bytes());
            out.extend_from_slice(&seg.max_i64.to_le_bytes());
            out.push(if seg.has_i64_bounds { 1 } else { 0 });
            out.extend_from_slice(&seg.page_id.to_le_bytes());
            out.extend_from_slice(&seg.byte_len.to_le_bytes());
            out.extend_from_slice(&seg.raw_bytes.to_le_bytes());
            out.push(seg.codec_e);
            out.push(seg.codec_v);
        }
        match self.ts_attr {
            Some(aid) => {
                out.push(1);
                out.extend_from_slice(&aid.to_le_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&self.ts_epoch_width.to_le_bytes());
        out.extend_from_slice(&(self.ts_epochs.len() as u32).to_le_bytes());
        for ep in &self.ts_epochs {
            out.extend_from_slice(&ep.epoch_id.to_le_bytes());
            out.extend_from_slice(&ep.min_ts.to_le_bytes());
            out.extend_from_slice(&ep.max_ts.to_le_bytes());
            out.extend_from_slice(&ep.min_e.to_le_bytes());
            out.extend_from_slice(&ep.max_e.to_le_bytes());
            out.extend_from_slice(&ep.row_count.to_le_bytes());
            out.extend_from_slice(&ep.col_page_id.to_le_bytes());
            out.extend_from_slice(&ep.col_byte_len.to_le_bytes());
        }
        out.extend_from_slice(&(self.wide_groups.len() as u32).to_le_bytes());
        for wg in &self.wide_groups {
            out.extend_from_slice(&wg.group_id.to_le_bytes());
            let nb = wg.name.as_bytes();
            out.extend_from_slice(&(nb.len() as u32).to_le_bytes());
            out.extend_from_slice(nb);
            out.extend_from_slice(&(wg.attr_ids.len() as u32).to_le_bytes());
            for &aid in &wg.attr_ids {
                out.extend_from_slice(&aid.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.wide_chunks.len() as u32).to_le_bytes());
        for wc in &self.wide_chunks {
            out.extend_from_slice(&wc.group_id.to_le_bytes());
            out.extend_from_slice(&wc.row_count.to_le_bytes());
            out.extend_from_slice(&wc.min_e.to_le_bytes());
            out.extend_from_slice(&wc.max_e.to_le_bytes());
            out.extend_from_slice(&wc.page_id.to_le_bytes());
            out.extend_from_slice(&wc.byte_len.to_le_bytes());
        }
        // M5.1 tail: HyperLogLog + EquiDepthHist sketches (`SLSKH1` magic guard)
        if !self.sketches.is_empty() {
            out.extend_from_slice(b"SLSKH1");
            out.extend_from_slice(&(self.sketches.len() as u32).to_le_bytes());
            for (&aid, sk) in &self.sketches {
                out.extend_from_slice(&aid.to_le_bytes());
                out.extend_from_slice(&sk.total_rows.to_le_bytes());
                for i in 0..HLL_M {
                    out.push(*sk.hll_e.regs.get(i).unwrap_or(&0));
                }
                for i in 0..HLL_M {
                    out.push(*sk.hll_v.regs.get(i).unwrap_or(&0));
                }
                out.extend_from_slice(&sk.hist_v.lo_bound);
                let nb = sk.hist_v.counts.len().min(MAX_HIST_BUCKETS);
                out.push(nb as u8);
                for i in 0..nb {
                    out.extend_from_slice(&sk.hist_v.hi_bounds[i]);
                    out.extend_from_slice(&sk.hist_v.counts[i].to_le_bytes());
                }
                out.extend_from_slice(&sk.hist_v.total_rows.to_le_bytes());
            }
        }
        // M6.1 tail: CAS Blob Catalog (`SLBLB1` magic guard)
        if !self.blobs.is_empty() {
            let bbytes = self.blobs.encode_bytes();
            out.extend_from_slice(b"SLBLB1");
            out.extend_from_slice(&(bbytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&bbytes);
        }
        // M6.2 tail: Front-compressed Long-Key AVE Prefix Index (`SLLPK1` magic guard)
        if !self.long_keys.is_empty() {
            let lbytes = self.long_keys.encode_bytes();
            out.extend_from_slice(b"SLLPK1");
            out.extend_from_slice(&(lbytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&lbytes);
        }
        // Stage 2 tail: auto-demoted AVE attrs (`SLADA1`) & columnar freshness seq (`SLCSQ1`)
        if !self.auto_demoted_ave.is_empty() {
            out.extend_from_slice(b"SLADA1");
            out.extend_from_slice(&(self.auto_demoted_ave.len() as u32).to_le_bytes());
            for &aid in &self.auto_demoted_ave {
                out.extend_from_slice(&aid.to_le_bytes());
            }
        }
        if self.columnar_seq != 0 {
            out.extend_from_slice(b"SLCSQ1");
            out.extend_from_slice(&self.columnar_seq.to_le_bytes());
        }
        // Append 32-byte BLAKE3 checksum
        let digest = strata::hash::blake3_hash(&out);
        out.extend_from_slice(&digest);
        out
    }

    pub fn decode_bytes(data: &[u8]) -> Option<Self> {
        if data.len() < 32 {
            return None;
        }
        let payload = &data[..data.len() - 32];
        let digest = strata::hash::blake3_hash(payload);
        if digest != data[data.len() - 32..] {
            return None;
        }
        let mut off = 0usize;
        let read_u32 = |off: &mut usize| -> Option<u32> {
            if *off + 4 > payload.len() { return None; }
            let v = u32::from_le_bytes(payload[*off..*off + 4].try_into().ok()?);
            *off += 4;
            Some(v)
        };
        let read_u64 = |off: &mut usize| -> Option<u64> {
            if *off + 8 > payload.len() { return None; }
            let v = u64::from_le_bytes(payload[*off..*off + 8].try_into().ok()?);
            *off += 8;
            Some(v)
        };
        let mut m = Manifest::default();
        let eav_l0_n = read_u32(&mut off)? as usize;
        for _ in 0..eav_l0_n {
            let rn = read_u32(&mut off)? as usize;
            let mut run = Vec::with_capacity(rn);
            for _ in 0..rn { run.push(read_eav_meta(payload, &mut off)?); }
            m.eav.l0.push(run);
        }
        let eav_l1_n = read_u32(&mut off)? as usize;
        for _ in 0..eav_l1_n { m.eav.l1.push(read_eav_meta(payload, &mut off)?); }
        let eav_l2_n = read_u32(&mut off)? as usize;
        for _ in 0..eav_l2_n { m.eav.l2.push(read_eav_meta(payload, &mut off)?); }

        let ave_l0_n = read_u32(&mut off)? as usize;
        for _ in 0..ave_l0_n {
            let rn = read_u32(&mut off)? as usize;
            let mut run = Vec::with_capacity(rn);
            for _ in 0..rn { run.push(read_ave_meta(payload, &mut off)?); }
            m.ave.l0.push(run);
        }
        let ave_l1_n = read_u32(&mut off)? as usize;
        for _ in 0..ave_l1_n { m.ave.l1.push(read_ave_meta(payload, &mut off)?); }
        let ave_l2_n = read_u32(&mut off)? as usize;
        for _ in 0..ave_l2_n { m.ave.l2.push(read_ave_meta(payload, &mut off)?); }

        let vae_l0_n = read_u32(&mut off)? as usize;
        for _ in 0..vae_l0_n {
            let rn = read_u32(&mut off)? as usize;
            let mut run = Vec::with_capacity(rn);
            for _ in 0..rn { run.push(read_vae_meta(payload, &mut off)?); }
            m.vae.l0.push(run);
        }
        let vae_l1_n = read_u32(&mut off)? as usize;
        for _ in 0..vae_l1_n { m.vae.l1.push(read_vae_meta(payload, &mut off)?); }
        let vae_l2_n = read_u32(&mut off)? as usize;
        for _ in 0..vae_l2_n { m.vae.l2.push(read_vae_meta(payload, &mut off)?); }

        let chunks_n = read_u32(&mut off)? as usize;
        for _ in 0..chunks_n {
            let page_id = read_u64(&mut off)?;
            let byte_len = read_u32(&mut off)?;
            let word_start = read_u64(&mut off)?;
            let word_count = read_u64(&mut off)?;
            m.arena_chunks.push(ArenaChunkMeta { page_id, byte_len, word_start, word_count });
        }
        let free_n = read_u32(&mut off)? as usize;
        for _ in 0..free_n {
            let s = read_u64(&mut off)?;
            let l = read_u64(&mut off)?;
            m.free_extents.push((s, l));
        }
        let quar_n = read_u32(&mut off)? as usize;
        for _ in 0..quar_n {
            let s = read_u64(&mut off)?;
            let l = read_u64(&mut off)?;
            m.quarantine_extents.push((s, l));
        }

        if off < payload.len() {
            let seg_n = read_u32(&mut off)? as usize;
            for _ in 0..seg_n {
                let aid = read_u32(&mut off)?;
                let count = read_u32(&mut off)?;
                let min_e = read_u64(&mut off)?;
                let max_e = read_u64(&mut off)?;
                if off + 32 > payload.len() { return None; }
                let mut min_kb = [0u8; 16];
                let mut max_kb = [0u8; 16];
                min_kb.copy_from_slice(&payload[off..off + 16]);
                max_kb.copy_from_slice(&payload[off + 16..off + 32]);
                off += 32;
                let min_i64 = read_u64(&mut off)? as i64;
                let max_i64 = read_u64(&mut off)? as i64;
                if off >= payload.len() { return None; }
                let has_i64_bounds = payload[off] != 0;
                off += 1;
                let page_id = read_u64(&mut off)?;
                let byte_len = read_u32(&mut off)?;
                let raw_bytes = read_u32(&mut off)?;
                if off + 2 > payload.len() { return None; }
                let codec_e = payload[off];
                let codec_v = payload[off + 1];
                off += 2;
                m.columnar_segments.push(ColumnarSegmentMeta {
                    aid,
                    count,
                    min_e,
                    max_e,
                    min_k: CollationKey16 { bytes: min_kb },
                    max_k: CollationKey16 { bytes: max_kb },
                    min_i64,
                    max_i64,
                    has_i64_bounds,
                    page_id,
                    byte_len,
                    raw_bytes,
                    codec_e,
                    codec_v,
                });
            }
            if off >= payload.len() { return None; }
            let has_ts = payload[off];
            off += 1;
            if has_ts == 1 {
                m.ts_attr = Some(read_u32(&mut off)?);
            } else if has_ts != 0 {
                return None;
            }
            m.ts_epoch_width = read_u64(&mut off)?;
            let ep_n = read_u32(&mut off)? as usize;
            for _ in 0..ep_n {
                let epoch_id = read_u64(&mut off)?;
                let min_ts = read_u64(&mut off)?;
                let max_ts = read_u64(&mut off)?;
                let min_e = read_u64(&mut off)?;
                let max_e = read_u64(&mut off)?;
                let row_count = read_u64(&mut off)?;
                let col_page_id = read_u64(&mut off)?;
                let col_byte_len = read_u32(&mut off)?;
                m.ts_epochs.push(TimeEpochMeta {
                    epoch_id,
                    min_ts,
                    max_ts,
                    min_e,
                    max_e,
                    row_count,
                    col_page_id,
                    col_byte_len,
                });
            }
            let wg_n = read_u32(&mut off)? as usize;
            for _ in 0..wg_n {
                let group_id = read_u32(&mut off)?;
                let nlen = read_u32(&mut off)? as usize;
                if off + nlen > payload.len() { return None; }
                let name = String::from_utf8(payload[off..off + nlen].to_vec()).ok()?;
                off += nlen;
                let alen = read_u32(&mut off)? as usize;
                let mut attr_ids = Vec::with_capacity(alen);
                for _ in 0..alen {
                    attr_ids.push(read_u32(&mut off)?);
                }
                m.wide_groups.push(WideGroupSchema { group_id, name, attr_ids });
            }
            let wc_n = read_u32(&mut off)? as usize;
            for _ in 0..wc_n {
                let group_id = read_u32(&mut off)?;
                let row_count = read_u32(&mut off)?;
                let min_e = read_u64(&mut off)?;
                let max_e = read_u64(&mut off)?;
                let page_id = read_u64(&mut off)?;
                let byte_len = read_u32(&mut off)?;
                m.wide_chunks.push(WideChunkMeta {
                    group_id,
                    row_count,
                    min_e,
                    max_e,
                    page_id,
                    byte_len,
                });
            }
            if off + 6 <= payload.len() && &payload[off..off + 6] == b"SLSKH1" {
                off += 6;
                let sk_n = read_u32(&mut off)? as usize;
                for _ in 0..sk_n {
                    let aid = read_u32(&mut off)?;
                    let total_rows = read_u64(&mut off)?;
                    if off + HLL_M * 2 + 17 > payload.len() { return None; }
                    let mut regs_e = Vec::with_capacity(HLL_M);
                    for j in 0..HLL_M {
                        regs_e.push(payload[off + j].min(HLL_MAX_RHO));
                    }
                    off += HLL_M;
                    let mut regs_v = Vec::with_capacity(HLL_M);
                    for j in 0..HLL_M {
                        regs_v.push(payload[off + j].min(HLL_MAX_RHO));
                    }
                    off += HLL_M;
                    let mut lo_bound = [0u8; 16];
                    lo_bound.copy_from_slice(&payload[off..off + 16]);
                    off += 16;
                    let nb = payload[off] as usize;
                    off += 1;
                    if nb > MAX_HIST_BUCKETS || off + nb * 24 + 8 > payload.len() {
                        return None;
                    }
                    let mut hi_bounds = Vec::with_capacity(nb);
                    let mut counts = Vec::with_capacity(nb);
                    for _ in 0..nb {
                        let mut hb = [0u8; 16];
                        hb.copy_from_slice(&payload[off..off + 16]);
                        off += 16;
                        let cnt = read_u64(&mut off)?;
                        hi_bounds.push(hb);
                        counts.push(cnt);
                    }
                    let hist_total = read_u64(&mut off)?;
                    m.sketches.insert(
                        aid,
                        AttrSketch {
                            hll_e: HyperLogLog64 { regs: regs_e },
                            hll_v: HyperLogLog64 { regs: regs_v },
                            hist_v: EquiDepthHist {
                                lo_bound,
                                hi_bounds,
                                counts,
                                total_rows: hist_total,
                            },
                            total_rows,
                        },
                    );
                }
            }
            if off + 6 <= payload.len() && &payload[off..off + 6] == b"SLBLB1" {
                off += 6;
                let blen = read_u32(&mut off)? as usize;
                if off + blen > payload.len() {
                    return None;
                }
                m.blobs = BlobCatalog::decode_bytes(&payload[off..off + blen])?;
                off += blen;
            }
            if off + 6 <= payload.len() && &payload[off..off + 6] == b"SLLPK1" {
                off += 6;
                let llen = read_u32(&mut off)? as usize;
                if off + llen > payload.len() {
                    return None;
                }
                m.long_keys = LongKeyIndex::decode_bytes(&payload[off..off + llen])?;
                off += llen;
            }
            if off + 6 <= payload.len() && &payload[off..off + 6] == b"SLADA1" {
                off += 6;
                let n = read_u32(&mut off)? as usize;
                for _ in 0..n {
                    m.auto_demoted_ave.insert(read_u32(&mut off)?);
                }
            }
            if off + 6 <= payload.len() && &payload[off..off + 6] == b"SLCSQ1" {
                off += 6;
                m.columnar_seq = read_u64(&mut off)?;
            }
        }

        if off != payload.len() {
            return None;
        }
        Some(m)
    }
}

#[inline]
fn eav_run_overlaps(
    metas: &[EavBlockMeta],
    lo_e: u64,
    lo_a: u32,
    lo_v: u64,
    hi_e: u64,
    hi_a: u32,
    hi_v: u64,
) -> bool {
    eav_run_overlaps_bloom(metas, lo_e, lo_a, lo_v, hi_e, hi_a, hi_v, None)
}

#[inline]
fn eav_run_overlaps_bloom(
    metas: &[EavBlockMeta],
    lo_e: u64,
    lo_a: u32,
    lo_v: u64,
    hi_e: u64,
    hi_a: u32,
    hi_v: u64,
    e_bloom: Option<u64>,
) -> bool {
    if metas.is_empty() {
        return false;
    }
    let idx = metas.partition_point(|m| cmp_eav_key(m.max_e, m.max_a, m.max_v, lo_e, lo_a, lo_v) < 0);
    for m in &metas[idx..] {
        if cmp_eav_key(m.min_e, m.min_a, m.min_v, hi_e, hi_a, hi_v) > 0 {
            break;
        }
        if let (Some(h), Some(ref b)) = (e_bloom, m.bloom) {
            if !b.may_contain_hash(h) {
                continue;
            }
        }
        return true;
    }
    false
}

#[inline]
fn ave_run_overlaps(
    metas: &[AveBlockMeta],
    a: u32,
    lo_k: &CollationKey16,
    lo_e: u64,
    hi_k: &CollationKey16,
    hi_e: u64,
) -> bool {
    ave_run_overlaps_bloom(metas, a, lo_k, lo_e, hi_k, hi_e, None)
}

#[inline]
fn ave_run_overlaps_bloom(
    metas: &[AveBlockMeta],
    a: u32,
    lo_k: &CollationKey16,
    lo_e: u64,
    hi_k: &CollationKey16,
    hi_e: u64,
    ak_bloom: Option<u64>,
) -> bool {
    if metas.is_empty() {
        return false;
    }
    let idx = metas.partition_point(|m| cmp_ave_key(m.max_a, &m.max_k, m.max_e, m.max_v, a, lo_k, lo_e, 0) < 0);
    for m in &metas[idx..] {
        if cmp_ave_key(m.min_a, &m.min_k, m.min_e, m.min_v, a, hi_k, hi_e, u64::MAX) > 0 {
            break;
        }
        if let (Some(h), Some(ref b)) = (ak_bloom, m.bloom) {
            if !b.may_contain_hash(h) {
                continue;
            }
        }
        return true;
    }
    false
}

#[inline]
fn vae_run_overlaps(
    metas: &[VaeBlockMeta],
    v_ref: u64,
    lo_a: u32,
    lo_e: u64,
    hi_a: u32,
    hi_e: u64,
) -> bool {
    if metas.is_empty() {
        return false;
    }
    let idx = metas.partition_point(|m| cmp_vae_key(m.max_vr, m.max_a, m.max_e, v_ref, lo_a, lo_e) < 0);
    idx < metas.len()
        && cmp_vae_key(metas[idx].min_vr, metas[idx].min_a, metas[idx].min_e, v_ref, hi_a, hi_e) <= 0
}
