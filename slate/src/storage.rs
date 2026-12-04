use vstd::prelude::*;
use crate::block::{PAGE_SIZE, stamp_page_checksum, verify_page_checksum};

verus! {

pub const SUPERBLOCK_MAGIC: u32 = 0x534C_5342u32; // "SLSB"
pub const SUPERBLOCK_VERSION: u32 = 1u32;
pub const FIRST_DATA_PAGE: u64 = 2u64;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Superblock {
    pub seq: u64,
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
    pub fn genesis() -> (s: Self) {
        Superblock {
            seq: 0u64,
            next_eid: 1u64,
            next_page: FIRST_DATA_PAGE,
            manifest_page: 0u64,
            manifest_len: 0u32,
            arena_page: 0u64,
            arena_len: 0u32,
            prev_commit_hash: [0u8; 32],
            root_merkle: [0u8; 32],
        }
    }

    pub fn slot_page(&self) -> (p: u64)
        ensures p == 0u64 || p == 1u64,
    {
        self.seq % 2u64
    }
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
    stamp_page_checksum(&mut page);
    page
}

pub fn decode_superblock(page: &[u8; 4096]) -> (res: Option<Superblock>)
    ensures
        match res {
            Some(sb) => sb.next_page >= FIRST_DATA_PAGE,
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
    if next_page < FIRST_DATA_PAGE {
        return None;
    }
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
    Some(Superblock {
        seq,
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

/// Verified dual-slot superblock recovery: selects the highest valid sequence
/// even if one slot suffered a torn write or bit-rot.
pub fn select_best_superblock(slot0: &[u8; 4096], slot1: &[u8; 4096]) -> (res: Option<Superblock>)
    ensures
        match res {
            Some(sb) => sb.next_page >= FIRST_DATA_PAGE,
            None => true,
        },
{
    let a = decode_superblock(slot0);
    let b = decode_superblock(slot1);
    match (a, b) {
        (Some(sa), Some(sb)) => {
            if sa.seq >= sb.seq { Some(sa) } else { Some(sb) }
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

pub trait Storage {
    fn page_count(&self) -> u64;
    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError>;
    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError>;
    fn sync(&mut self) -> Result<(), StorageError>;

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
}

impl FileStorage {
    pub fn open(path: &std::path::Path) -> Result<Self, StorageError> {
        use std::io::Seek;
        let mut file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .open(path)
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let len = file.seek(std::io::SeekFrom::End(0)).map_err(|e| StorageError::Io(e.to_string()))?;
        let pages = len / (PAGE_SIZE as u64);
        Ok(Self { file, pages })
    }
}

impl Storage for FileStorage {
    fn page_count(&self) -> u64 {
        self.pages
    }

    fn read_page(&self, page_id: u64, out: &mut [u8; PAGE_SIZE]) -> Result<(), StorageError> {
        use std::os::unix::fs::FileExt;
        let off = page_id.checked_mul(PAGE_SIZE as u64).ok_or(StorageError::OutOfBounds)?;
        self.file.read_exact_at(out, off).map_err(|e| StorageError::Io(e.to_string()))
    }

    fn write_page(&mut self, page_id: u64, data: &[u8; PAGE_SIZE]) -> Result<(), StorageError> {
        use std::os::unix::fs::FileExt;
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
