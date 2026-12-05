use vstd::prelude::*;
use crate::block::{PAGE_SIZE, stamp_page_checksum, verify_page_checksum};

verus! {

pub const SUPERBLOCK_MAGIC: u32 = 0x534C_5342u32; // "SLSB"
pub const SUPERBLOCK_VERSION: u32 = 3u32;
pub const WAL_MAGIC: u32 = 0x534C_574Cu32; // "SLWL"
pub const WAL_START_PAGE: u64 = 2u64;
pub const MIN_WAL_PAGES: u64 = 64u64;
pub const WAL_PAGES: u64 = 256u64;
pub const FILE_WAL_PAGES: u64 = 4096u64; // 16 MiB ring (8 MiB per ping-pong half)
pub const MAX_WAL_PAGES: u64 = 65536u64;
pub const FIRST_DATA_PAGE: u64 = WAL_START_PAGE + WAL_PAGES;
pub const WAL_HEADER_SIZE: usize = 104usize;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Superblock {
    pub seq: u64,
    pub wal_epoch: u64,
    pub wal_pages: u64,
    pub next_eid: u64,
    pub next_page: u64,
    pub manifest_page: u64,
    pub manifest_len: u32,
    pub arena_page: u64,
    pub arena_len: u32,
    pub prev_commit_hash: [u8; 32],
    pub root_merkle: [u8; 32],
}

impl Superblock {
    pub fn genesis() -> (s: Self)
        ensures
            s.wal_pages >= MIN_WAL_PAGES && s.wal_pages <= MAX_WAL_PAGES,
            s.next_page >= WAL_START_PAGE + s.wal_pages,
    {
        Self::genesis_with_wal_pages(WAL_PAGES)
    }

    pub fn genesis_with_wal_pages(wal_pages: u64) -> (s: Self)
        requires MIN_WAL_PAGES <= wal_pages && wal_pages <= MAX_WAL_PAGES,
        ensures
            s.wal_pages == wal_pages,
            s.wal_pages >= MIN_WAL_PAGES && s.wal_pages <= MAX_WAL_PAGES,
            s.next_page == WAL_START_PAGE + wal_pages,
    {
        Superblock {
            seq: 0u64,
            wal_epoch: 0u64,
            wal_pages,
            next_eid: 1u64,
            next_page: WAL_START_PAGE + wal_pages,
            manifest_page: 0u64,
            manifest_len: 0u32,
            arena_page: 0u64,
            arena_len: 0u32,
            prev_commit_hash: [0u8; 32],
            root_merkle: [0u8; 32],
        }
    }

    pub fn first_data_page(&self) -> (p: u64)
        requires self.wal_pages <= MAX_WAL_PAGES,
        ensures p == WAL_START_PAGE + self.wal_pages,
    {
        WAL_START_PAGE + self.wal_pages
    }

    pub fn slot_page(&self) -> (p: u64)
        ensures p == 0u64 || p == 1u64,
    {
        self.wal_epoch % 2u64
    }
}

/// Ping-pong WAL half bounds for `wal_epoch`: even epochs write to the first half
/// `[WAL_START_PAGE, WAL_START_PAGE + half)` and odd epochs to the second half,
/// allowing background checkpoints of the completed half to run concurrently with
/// foreground WAL appends in the active half.
pub fn wal_half_bounds(wal_pages: u64, wal_epoch: u64) -> (res: (u64, u64))
    requires MIN_WAL_PAGES <= wal_pages && wal_pages <= MAX_WAL_PAGES,
    ensures
        res.0 >= WAL_START_PAGE,
        res.1 >= 1u64,
        res.1 <= MAX_WAL_PAGES,
        res.0 + res.1 <= WAL_START_PAGE + wal_pages,
{
    if wal_pages < 128u64 {
        (WAL_START_PAGE, wal_pages)
    } else {
        let half = wal_pages / 2u64;
        if wal_epoch % 2u64 == 0u64 {
            (WAL_START_PAGE, half)
        } else {
            (WAL_START_PAGE + half, wal_pages - half)
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WalHeader {
    pub wal_epoch: u64,
    pub wal_seq: u64,
    pub n_pages: u32,
    pub payload_len: u32,
    pub prev_hash: [u8; 32],
    pub next_eid: u64,
}

fn sb_write_u32_le(buf: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(buf)@.len(),
    ensures final(buf)@.len() == old(buf)@.len(),
{
    buf[off] = (v & 0xFFu32) as u8;
    buf[off + 1] = ((v >> 8u32) & 0xFFu32) as u8;
    buf[off + 2] = ((v >> 16u32) & 0xFFu32) as u8;
    buf[off + 3] = ((v >> 24u32) & 0xFFu32) as u8;
}

fn sb_read_u32_le(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf@.len(),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn sb_write_u64_le(buf: &mut [u8], off: usize, v: u64)
    requires off + 8 <= old(buf)@.len(),
    ensures final(buf)@.len() == old(buf)@.len(),
{
    buf[off] = (v & 0xFFu64) as u8;
    buf[off + 1] = ((v >> 8u64) & 0xFFu64) as u8;
    buf[off + 2] = ((v >> 16u64) & 0xFFu64) as u8;
    buf[off + 3] = ((v >> 24u64) & 0xFFu64) as u8;
    buf[off + 4] = ((v >> 32u64) & 0xFFu64) as u8;
    buf[off + 5] = ((v >> 40u64) & 0xFFu64) as u8;
    buf[off + 6] = ((v >> 48u64) & 0xFFu64) as u8;
    buf[off + 7] = ((v >> 56u64) & 0xFFu64) as u8;
}

fn sb_read_u64_le(buf: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= buf@.len(),
{
    (buf[off] as u64)
        | ((buf[off + 1] as u64) << 8u64)
        | ((buf[off + 2] as u64) << 16u64)
        | ((buf[off + 3] as u64) << 24u64)
        | ((buf[off + 4] as u64) << 32u64)
        | ((buf[off + 5] as u64) << 40u64)
        | ((buf[off + 6] as u64) << 48u64)
        | ((buf[off + 7] as u64) << 56u64)
}

pub fn encode_superblock(sb: &Superblock) -> (page: [u8; 4096]) {
    let mut page = [0u8; 4096];
    sb_write_u32_le(&mut page, 0, SUPERBLOCK_MAGIC);
    sb_write_u32_le(&mut page, 4, SUPERBLOCK_VERSION);
    sb_write_u64_le(&mut page, 8, sb.seq);
    sb_write_u32_le(&mut page, 16, sb.manifest_len);
    sb_write_u32_le(&mut page, 20, sb.arena_len);
    // bytes 32..64 = checksum
    sb_write_u64_le(&mut page, 64, sb.next_eid);
    sb_write_u64_le(&mut page, 72, sb.next_page);
    sb_write_u64_le(&mut page, 80, sb.manifest_page);
    sb_write_u64_le(&mut page, 88, sb.arena_page);
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        page[96 + i] = sb.prev_commit_hash[i];
        page[128 + i] = sb.root_merkle[i];
        i = i + 1;
    }
    sb_write_u64_le(&mut page, 160, sb.wal_epoch);
    sb_write_u64_le(&mut page, 168, sb.wal_pages);
    stamp_page_checksum(&mut page);
    page
}

pub fn decode_superblock(page: &[u8; 4096]) -> (res: Option<Superblock>)
    ensures
        match res {
            Some(sb) =>
                sb.wal_pages >= MIN_WAL_PAGES
                    && sb.wal_pages <= MAX_WAL_PAGES
                    && sb.next_page >= WAL_START_PAGE + sb.wal_pages,
            None => true,
        },
{
    if !verify_page_checksum(page) {
        return None;
    }
    if sb_read_u32_le(page, 0) != SUPERBLOCK_MAGIC || sb_read_u32_le(page, 4) != SUPERBLOCK_VERSION {
        return None;
    }
    let seq = sb_read_u64_le(page, 8);
    let manifest_len = sb_read_u32_le(page, 16);
    let arena_len = sb_read_u32_le(page, 20);
    let next_eid = sb_read_u64_le(page, 64);
    let next_page = sb_read_u64_le(page, 72);
    let manifest_page = sb_read_u64_le(page, 80);
    let arena_page = sb_read_u64_le(page, 88);
    let mut prev_commit_hash = [0u8; 32];
    let mut root_merkle = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        prev_commit_hash[i] = page[96 + i];
        root_merkle[i] = page[128 + i];
        i = i + 1;
    }
    let wal_epoch = sb_read_u64_le(page, 160);
    let raw_wp = sb_read_u64_le(page, 168);
    let wal_pages = if raw_wp == 0u64 { WAL_PAGES } else { raw_wp };
    if wal_pages < MIN_WAL_PAGES || wal_pages > MAX_WAL_PAGES {
        return None;
    }
    if next_page < WAL_START_PAGE + wal_pages {
        return None;
    }
    Some(Superblock {
        seq,
        wal_epoch,
        wal_pages,
        next_eid,
        next_page,
        manifest_page,
        manifest_len,
        arena_page,
        arena_len,
        prev_commit_hash,
        root_merkle,
    })
}

/// Verified WAL frame header encoder (checksum is stamped over the full frame outside).
pub fn write_wal_header_fields(first_page: &mut [u8], hdr: &WalHeader)
    requires
        old(first_page)@.len() == 4096,
        hdr.n_pages >= 1u32,
    ensures
        final(first_page)@.len() == 4096,
{
    sb_write_u32_le(first_page, 0, WAL_MAGIC);
    sb_write_u32_le(first_page, 4, 0u32);
    sb_write_u64_le(first_page, 8, hdr.wal_epoch);
    sb_write_u64_le(first_page, 16, hdr.wal_seq);
    sb_write_u32_le(first_page, 24, hdr.n_pages);
    sb_write_u32_le(first_page, 28, hdr.payload_len);
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            first_page@.len() == 4096,
        decreases 32 - i,
    {
        first_page[32 + i] = 0u8;
        first_page[64 + i] = hdr.prev_hash[i];
        i = i + 1;
    }
    sb_write_u64_le(first_page, 96, hdr.next_eid);
}

/// Verified WAL frame header parser checking magic, epoch, seq, page bounds, and payload length.
pub fn parse_wal_header_fields(
    first_page: &[u8; 4096],
    expected_epoch: u64,
    expected_seq: u64,
    remaining_wal_pages: u64,
    max_wal_pages: u64,
) -> (res: Option<WalHeader>)
    requires max_wal_pages <= MAX_WAL_PAGES,
    ensures
        match res {
            Some(h) =>
                h.wal_epoch == expected_epoch
                    && h.wal_seq == expected_seq
                    && h.n_pages >= 1u32
                    && (h.n_pages as u64) <= remaining_wal_pages
                    && (h.n_pages as u64) <= max_wal_pages
                    && (h.payload_len as usize) + WAL_HEADER_SIZE <= (h.n_pages as usize) * 4096,
            None => true,
        },
{
    if sb_read_u32_le(first_page, 0) != WAL_MAGIC || sb_read_u32_le(first_page, 4) != 0u32 {
        return None;
    }
    let wal_epoch = sb_read_u64_le(first_page, 8);
    if wal_epoch != expected_epoch {
        return None;
    }
    let wal_seq = sb_read_u64_le(first_page, 16);
    if wal_seq != expected_seq {
        return None;
    }
    let n_pages = sb_read_u32_le(first_page, 24);
    if n_pages == 0u32 || (n_pages as u64) > remaining_wal_pages || (n_pages as u64) > max_wal_pages {
        return None;
    }
    let payload_len = sb_read_u32_le(first_page, 28);
    let max_cap = (n_pages as usize) * 4096usize;
    if max_cap < WAL_HEADER_SIZE || (payload_len as usize) > max_cap - WAL_HEADER_SIZE {
        return None;
    }
    let mut prev_hash = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        prev_hash[i] = first_page[64 + i];
        i = i + 1;
    }
    let next_eid = sb_read_u64_le(first_page, 96);
    Some(WalHeader {
        wal_epoch,
        wal_seq,
        n_pages,
        payload_len,
        prev_hash,
        next_eid,
    })
}

/// Verified dual-slot superblock recovery: selects the highest valid sequence
/// even if one slot suffered a torn write or bit-rot.
pub fn select_best_superblock(slot0: &[u8; 4096], slot1: &[u8; 4096]) -> (res: Option<Superblock>)
    ensures
        match res {
            Some(sb) =>
                sb.wal_pages >= MIN_WAL_PAGES
                    && sb.wal_pages <= MAX_WAL_PAGES
                    && sb.next_page >= WAL_START_PAGE + sb.wal_pages,
            None => true,
        },
{
    let a = decode_superblock(slot0);
    let b = decode_superblock(slot1);
    match (a, b) {
        (Some(sa), Some(sb)) => {
            if sa.wal_epoch > sb.wal_epoch || (sa.wal_epoch == sb.wal_epoch && sa.seq >= sb.seq) {
                Some(sa)
            } else {
                Some(sb)
            }
        }
        (Some(sa), None) => Some(sa),
        (None, Some(sb)) => Some(sb),
        (None, None) => None,
    }
}

} // verus!

// ============================================================================
// Sans-IO Storage Trait + MemStorage + FileStorage + FaultySimStorage
// ============================================================================

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StorageError {
    OutOfBounds,
    Io(String),
    ChecksumMismatch,
    SimulatedCrash,
    CorruptSuperblock,
}

pub trait Storage: Send + Sync {
    fn page_count(&self) -> u64;
    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError>;
    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError>;
    fn sync(&mut self) -> Result<(), StorageError>;

    fn preferred_wal_pages(&self) -> u64 {
        WAL_PAGES
    }

    fn preallocate_wal(&mut self, _wal_pages: u64) -> Result<(), StorageError> {
        Ok(())
    }

    fn clone_shared_handle(&self) -> Option<Self>
    where
        Self: Sized,
    {
        None
    }

    fn write_pages_contiguous(&mut self, start_page: u64, bytes: &[u8]) -> Result<(), StorageError> {
        let mut off = 0usize;
        let mut p = start_page;
        while off < bytes.len() {
            let mut page = [0u8; PAGE_SIZE];
            let end = (off + PAGE_SIZE).min(bytes.len());
            page[..end - off].copy_from_slice(&bytes[off..end]);
            self.write_page(p, &page)?;
            off += PAGE_SIZE;
            p += 1;
        }
        Ok(())
    }

    fn read_pages_contiguous(&self, start_page: u64, total_bytes: usize) -> Result<Vec<u8>, StorageError> {
        let mut out = Vec::with_capacity(total_bytes);
        let mut rem = total_bytes;
        let mut p = start_page;
        let mut page = [0u8; PAGE_SIZE];
        while rem > 0 {
            self.read_page(p, &mut page)?;
            let take = rem.min(PAGE_SIZE);
            out.extend_from_slice(&page[..take]);
            rem -= take;
            p += 1;
        }
        Ok(out)
    }

    /// Cryptographically zero a range of pages on disk/memory.
    fn secure_wipe_pages(&mut self, start_page: u64, count: u64) -> Result<(), StorageError> {
        let zero = [0u8; PAGE_SIZE];
        for i in 0..count {
            self.write_page(start_page + i, &zero)?;
        }
        Ok(())
    }
}

#[derive(Clone, Default)]
pub struct MemStorage {
    pub pages: Vec<[u8; PAGE_SIZE]>,
    pub sync_count: u64,
}

impl MemStorage {
    pub fn new() -> Self {
        Self { pages: Vec::new(), sync_count: 0 }
    }
}

impl Storage for MemStorage {
    fn page_count(&self) -> u64 {
        self.pages.len() as u64
    }

    fn preferred_wal_pages(&self) -> u64 {
        4096u64
    }

    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError> {
        let idx = page_id as usize;
        if idx >= self.pages.len() {
            return Err(StorageError::OutOfBounds);
        }
        *out = self.pages[idx];
        Ok(())
    }

    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError> {
        let idx = page_id as usize;
        if idx >= self.pages.len() {
            self.pages.resize(idx + 1, [0u8; PAGE_SIZE]);
        }
        self.pages[idx] = *data;
        Ok(())
    }

    fn sync(&mut self) -> Result<(), StorageError> {
        self.sync_count += 1;
        Ok(())
    }
}

pub struct FileStorage {
    file: std::fs::File,
    pages: u64,
    prealloc_pages: u64,
}

impl FileStorage {
    pub fn open(path: &std::path::Path) -> Result<Self, StorageError> {
        use std::io::Seek;
        let existed = path.exists();
        let mut file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .open(path)
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let len = file.seek(std::io::SeekFrom::End(0)).map_err(|e| StorageError::Io(e.to_string()))?;
        let pages = len / (PAGE_SIZE as u64);
        if !existed {
            if let Some(parent) = path.parent() {
                if !parent.as_os_str().is_empty() {
                    if let Ok(dir) = std::fs::File::open(parent) {
                        let _ = dir.sync_all();
                    }
                }
            }
        }
        Ok(Self {
            file,
            pages,
            prealloc_pages: pages,
        })
    }

    fn ensure_prealloc(&mut self, _end_page: u64) -> Result<(), StorageError> {
        Ok(())
    }
}

impl Storage for FileStorage {
    fn page_count(&self) -> u64 {
        self.pages
    }

    fn preferred_wal_pages(&self) -> u64 {
        FILE_WAL_PAGES
    }

    fn preallocate_wal(&mut self, wal_pages: u64) -> Result<(), StorageError> {
        // Materialize contiguous physical blocks for the WAL ring once at genesis so
        // steady-state WAL writes are pure overwrites without ext4 extent-tree splits.
        let zeros = vec![0u8; 64 * PAGE_SIZE];
        let mut p = WAL_START_PAGE;
        let end = WAL_START_PAGE + wal_pages;
        while p < end {
            let chunk_pages = (end - p).min(64) as usize;
            let byte_len = chunk_pages * PAGE_SIZE;
            self.write_pages_contiguous(p, &zeros[..byte_len])?;
            p += chunk_pages as u64;
        }
        Ok(())
    }

    fn clone_shared_handle(&self) -> Option<Self> {
        self.file.try_clone().ok().map(|f| Self {
            file: f,
            pages: self.pages,
            prealloc_pages: self.prealloc_pages,
        })
    }

    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError> {
        use std::os::unix::fs::FileExt;
        let off = page_id.checked_mul(PAGE_SIZE as u64).ok_or(StorageError::OutOfBounds)?;
        self.file.read_exact_at(out, off).map_err(|e| StorageError::Io(e.to_string()))
    }

    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError> {
        use std::os::unix::fs::FileExt;
        self.ensure_prealloc(page_id + 1)?;
        let off = page_id.checked_mul(PAGE_SIZE as u64).ok_or(StorageError::OutOfBounds)?;
        self.file.write_all_at(data, off).map_err(|e| StorageError::Io(e.to_string()))?;
        if page_id + 1 > self.pages {
            self.pages = page_id + 1;
        }
        Ok(())
    }

    fn sync(&mut self) -> Result<(), StorageError> {
        self.file.sync_data().map_err(|e| StorageError::Io(e.to_string()))
    }

    fn write_pages_contiguous(&mut self, start_page: u64, bytes: &[u8]) -> Result<(), StorageError> {
        use std::os::unix::fs::FileExt;
        if bytes.is_empty() {
            return Ok(());
        }
        let n_pages = (bytes.len() + PAGE_SIZE - 1) / PAGE_SIZE;
        let end_page = start_page + (n_pages as u64);
        self.ensure_prealloc(end_page)?;
        let padded_len = n_pages * PAGE_SIZE;
        let off = start_page.checked_mul(PAGE_SIZE as u64).ok_or(StorageError::OutOfBounds)?;
        if bytes.len() == padded_len {
            self.file.write_all_at(bytes, off).map_err(|e| StorageError::Io(e.to_string()))?;
        } else {
            let mut buf = vec![0u8; padded_len];
            buf[..bytes.len()].copy_from_slice(bytes);
            self.file.write_all_at(&buf, off).map_err(|e| StorageError::Io(e.to_string()))?;
        }
        if end_page > self.pages {
            self.pages = end_page;
        }
        Ok(())
    }

    fn read_pages_contiguous(&self, start_page: u64, total_bytes: usize) -> Result<Vec<u8>, StorageError> {
        use std::os::unix::fs::FileExt;
        if total_bytes == 0 {
            return Ok(Vec::new());
        }
        let off = start_page.checked_mul(PAGE_SIZE as u64).ok_or(StorageError::OutOfBounds)?;
        let mut out = vec![0u8; total_bytes];
        self.file.read_exact_at(&mut out, off).map_err(|e| StorageError::Io(e.to_string()))?;
        Ok(out)
    }
}

/// TigerBeetle VOPR-inspired deterministic simulation storage:
/// buffers unflushed writes between `sync()` calls and can simulate
/// crashes (dropping/reordering unflushed writes, torn page writes, bit-rot).
#[derive(Clone)]
pub struct FaultySimStorage {
    durable: Vec<[u8; PAGE_SIZE]>,
    pending: Vec<(u64, [u8; PAGE_SIZE])>,
    pub seed: u64,
    pub crash_after_writes: Option<u64>,
    pub writes_since_sync: u64,
    pub total_writes: u64,
    pub total_syncs: u64,
}

impl FaultySimStorage {
    pub fn new(seed: u64) -> Self {
        Self {
            durable: Vec::new(),
            pending: Vec::new(),
            seed,
            crash_after_writes: None,
            writes_since_sync: 0,
            total_writes: 0,
            total_syncs: 0,
        }
    }

    fn next_rand(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.seed = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// Simulate a power-loss crash: randomly apply a subset of pending writes
    /// (including optionally tearing one page in half!), then discard remaining pending writes.
    pub fn crash_and_recover(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        for (pid, page) in pending {
            let r = self.next_rand() % 4;
            let idx = pid as usize;
            if r == 0 {
                // dropped
            } else if r == 1 {
                // torn write (first half written, second half old/zero)
                if idx >= self.durable.len() {
                    self.durable.resize(idx + 1, [0u8; PAGE_SIZE]);
                }
                self.durable[idx][..2048].copy_from_slice(&page[..2048]);
            } else {
                // persisted
                if idx >= self.durable.len() {
                    self.durable.resize(idx + 1, [0u8; PAGE_SIZE]);
                }
                self.durable[idx] = page;
            }
        }
        self.writes_since_sync = 0;
        self.crash_after_writes = None;
    }

    /// Inject a single-bit flip on a durable page to verify BLAKE3 bit-rot detection.
    pub fn inject_bit_rot(&mut self, page_id: u64, byte_off: usize) -> bool {
        let idx = page_id as usize;
        if idx < self.durable.len() && byte_off < PAGE_SIZE {
            self.durable[idx][byte_off] ^= 0x01;
            true
        } else {
            false
        }
    }
}

impl Storage for FaultySimStorage {
    fn page_count(&self) -> u64 {
        let mut max_p = self.durable.len() as u64;
        for (pid, _) in &self.pending {
            if *pid + 1 > max_p {
                max_p = *pid + 1;
            }
        }
        max_p
    }

    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError> {
        for (pid, page) in self.pending.iter().rev() {
            if *pid == page_id {
                *out = *page;
                return Ok(());
            }
        }
        let idx = page_id as usize;
        if idx >= self.durable.len() {
            return Err(StorageError::OutOfBounds);
        }
        *out = self.durable[idx];
        Ok(())
    }

    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError> {
        if let Some(limit) = self.crash_after_writes {
            if self.writes_since_sync >= limit {
                self.crash_and_recover();
                return Err(StorageError::SimulatedCrash);
            }
        }
        self.writes_since_sync += 1;
        self.total_writes += 1;
        self.pending.push((page_id, *data));
        Ok(())
    }

    fn sync(&mut self) -> Result<(), StorageError> {
        let pending = std::mem::take(&mut self.pending);
        for (pid, page) in pending {
            let idx = pid as usize;
            if idx >= self.durable.len() {
                self.durable.resize(idx + 1, [0u8; PAGE_SIZE]);
            }
            self.durable[idx] = page;
        }
        self.writes_since_sync = 0;
        self.total_syncs += 1;
        Ok(())
    }
}
