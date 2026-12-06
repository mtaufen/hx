use vstd::prelude::*;
use std::collections::HashMap;
use strata::hash::blake3_hash;
use strata::node::{header_kind, header_len, make_rel_ref, pack_header, resolve_rel_addr};
use strata::strata::StrataStore;
use strata::val64::{KIND_EXT, Val64, ValTag, decode_ref44, val_tag};
use crate::collation::{CollationKey16, RANK_BIN, RANK_STR, encode_bytes_key16};
use crate::lsm::PageAlloc;
use crate::storage::{Storage, StorageError};
use crate::block::PAGE_SIZE;

verus! {

pub const BLOB_INLINE_THRESHOLD: usize = 4096usize;
pub const BLOB_DEFAULT_CHUNK_SIZE: usize = 262144usize; // 256 KiB
pub const BLOB_MAX_CHUNK_SIZE: usize = 4194304usize;    // 4 MiB
pub const BLOB_EXT_MAGIC_MASK: u64 = 0xFFFF_FFFF_FFFF_FFFEu64;
pub const BLOB_EXT_MAGIC_BASE: u64 = 0x534C_424C_4F42_0000u64; // "SLBLOB\0\0"
pub const BLOB_REF_PAYLOAD_WORDS: usize = 9usize;

pub const BLOB_CODEC_RAW: u8 = 0u8;
pub const BLOB_CODEC_RLE: u8 = 1u8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlobRef {
    pub is_str: bool,
    pub total_len: u64,
    pub chunk_count: u64,
    pub root_hash: [u8; 32],
    pub key16: [u8; 16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChunkSlicePlan {
    pub chunk_idx: usize,
    pub in_chunk_off: usize,
    pub copy_len: usize,
}

pub open spec fn spec_sum_u64(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (s[0] as int) + spec_sum_u64(s.subrange(1, s.len() as int))
    }
}

pub fn le_bytes_to_u64(b: &[u8], off: usize) -> (w: u64)
    requires
        off + 8 <= b@.len(),
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

pub fn u64_to_le_bytes(w: u64, out: &mut [u8], off: usize)
    requires
        off + 8 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall |i: int| 0 <= i < off ==> final(out)@[i] == old(out)@[i],
        forall |i: int| off + 8 <= i < final(out)@.len() ==> final(out)@[i] == old(out)@[i],
{
    out[off] = (w & 0xFFu64) as u8;
    out[off + 1] = ((w >> 8u64) & 0xFFu64) as u8;
    out[off + 2] = ((w >> 16u64) & 0xFFu64) as u8;
    out[off + 3] = ((w >> 24u64) & 0xFFu64) as u8;
    out[off + 4] = ((w >> 32u64) & 0xFFu64) as u8;
    out[off + 5] = ((w >> 40u64) & 0xFFu64) as u8;
    out[off + 6] = ((w >> 48u64) & 0xFFu64) as u8;
    out[off + 7] = ((w >> 56u64) & 0xFFu64) as u8;
}

/// Verified round-trip helper: encode a `BlobRef` into 9 `u64` payload words.
pub fn encode_blob_ref_words(r: &BlobRef) -> (words: [u64; 9])
    ensures
        (words[0] & BLOB_EXT_MAGIC_MASK) == BLOB_EXT_MAGIC_BASE,
        words[1] == r.total_len,
        words[2] == r.chunk_count,
{
    let flags: u64 = if r.is_str { 1u64 } else { 0u64 };
    let magic_word: u64 = BLOB_EXT_MAGIC_BASE | flags;
    proof {
        assert((BLOB_EXT_MAGIC_BASE & BLOB_EXT_MAGIC_MASK) == BLOB_EXT_MAGIC_BASE) by (bit_vector);
        assert(((BLOB_EXT_MAGIC_BASE | 1u64) & BLOB_EXT_MAGIC_MASK) == BLOB_EXT_MAGIC_BASE) by (bit_vector);
        assert(((BLOB_EXT_MAGIC_BASE | 0u64) & BLOB_EXT_MAGIC_MASK) == BLOB_EXT_MAGIC_BASE) by (bit_vector);
    }
    let h0 = le_bytes_to_u64(&r.root_hash, 0);
    let h1 = le_bytes_to_u64(&r.root_hash, 8);
    let h2 = le_bytes_to_u64(&r.root_hash, 16);
    let h3 = le_bytes_to_u64(&r.root_hash, 24);
    let k0 = le_bytes_to_u64(&r.key16, 0);
    let k1 = le_bytes_to_u64(&r.key16, 8);
    [magic_word, r.total_len, r.chunk_count, h0, h1, h2, h3, k0, k1]
}

/// Verified decoder: extract a `BlobRef` from 9 `u64` payload words.
pub fn decode_blob_ref_words(words: &[u64]) -> (res: Option<BlobRef>)
    requires
        words@.len() >= 9,
    ensures
        res.is_some() <==> (words@[0] & BLOB_EXT_MAGIC_MASK) == BLOB_EXT_MAGIC_BASE,
        res.is_some() ==> res.unwrap().total_len == words@[1] && res.unwrap().chunk_count == words@[2],
{
    let w0 = words[0];
    if (w0 & BLOB_EXT_MAGIC_MASK) != BLOB_EXT_MAGIC_BASE {
        return None;
    }
    let is_str = (w0 & 1u64) != 0u64;
    let total_len = words[1];
    let chunk_count = words[2];
    let mut root_hash = [0u8; 32];
    u64_to_le_bytes(words[3], &mut root_hash, 0);
    u64_to_le_bytes(words[4], &mut root_hash, 8);
    u64_to_le_bytes(words[5], &mut root_hash, 16);
    u64_to_le_bytes(words[6], &mut root_hash, 24);
    let mut key16 = [0u8; 16];
    u64_to_le_bytes(words[7], &mut key16, 0);
    u64_to_le_bytes(words[8], &mut key16, 8);
    Some(BlobRef {
        is_str,
        total_len,
        chunk_count,
        root_hash,
        key16,
    })
}

/// Verified range-read chunk planner: maps `[offset .. offset + req_len)` across
/// chunks of `chunk_lens` with zero overflow and guaranteed slice bounds.
pub fn plan_chunk_ranges(
    offset: u64,
    req_len: usize,
    chunk_lens: &[u64],
) -> (plans: Vec<ChunkSlicePlan>)
    requires
        forall |k: int| 0 <= k < chunk_lens@.len() ==> chunk_lens@[k] <= BLOB_MAX_CHUNK_SIZE as u64,
    ensures
        forall |i: int| 0 <= i < plans@.len() ==>
            plans@[i].chunk_idx < chunk_lens@.len()
            && plans@[i].in_chunk_off + plans@[i].copy_len <= (chunk_lens@[plans@[i].chunk_idx as int] as usize)
            && plans@[i].copy_len > 0,
{
    let mut out: Vec<ChunkSlicePlan> = Vec::new();
    if req_len == 0usize {
        return out;
    }
    let mut rem: usize = req_len;
    let mut cur_off: u64 = offset;
    let mut pos: u64 = 0u64;
    let n = chunk_lens.len();
    let mut i: usize = 0usize;
    while i < n && rem > 0usize
        invariant
            0 <= i <= n,
            n == chunk_lens@.len(),
            rem <= req_len,
            forall |k: int| 0 <= k < chunk_lens@.len() ==> chunk_lens@[k] <= BLOB_MAX_CHUNK_SIZE as u64,
            forall |j: int| 0 <= j < out@.len() ==>
                out@[j].chunk_idx < chunk_lens@.len()
                && out@[j].in_chunk_off + out@[j].copy_len <= (chunk_lens@[out@[j].chunk_idx as int] as usize)
                && out@[j].copy_len > 0,
        decreases n - i,
    {
        let clen = chunk_lens[i];
        if clen > 0u64 && pos <= u64::MAX - clen {
            let chunk_end = pos + clen;
            if cur_off < chunk_end && cur_off >= pos {
                let in_off_u64 = cur_off - pos;
                let avail_u64 = clen - in_off_u64;
                let in_off = in_off_u64 as usize;
                let avail = avail_u64 as usize;
                let take = if rem < avail { rem } else { avail };
                if take > 0usize {
                    out.push(ChunkSlicePlan {
                        chunk_idx: i,
                        in_chunk_off: in_off,
                        copy_len: take,
                    });
                    cur_off = cur_off + (take as u64);
                    rem = rem - take;
                }
            }
            pos = chunk_end;
        }
        i = i + 1;
    }
    out
}

/// Verified byte-run compression (`[count_minus_1: u8, val: u8]` pairs or literal fallback).
/// Guarantees bounded output (`<= 2 * data.len()`).
pub fn compress_chunk_rle(data: &[u8]) -> (res: (u8, Vec<u8>))
    requires
        data@.len() <= BLOB_MAX_CHUNK_SIZE,
    ensures
        res.0 == BLOB_CODEC_RAW ==> res.1@.len() == data@.len(),
        res.0 == BLOB_CODEC_RLE ==> res.1@.len() <= data@.len(),
{
    let n = data.len();
    if n < 32usize {
        return (BLOB_CODEC_RAW, clone_slice(data));
    }
    let mut rle: Vec<u8> = Vec::new();
    let mut i: usize = 0usize;
    while i < n
        invariant
            0 <= i <= n,
            n == data@.len(),
            n <= BLOB_MAX_CHUNK_SIZE,
            rle@.len() <= 2 * i,
        decreases n - i,
    {
        let byte = data[i];
        let mut run: usize = 1usize;
        while i + run < n && run < 255usize && data[i + run] == byte
            invariant
                1 <= run <= 255,
                i + run <= n,
                n == data@.len(),
            decreases n - (i + run),
        {
            run = run + 1;
        }
        if rle.len() + 2 > n {
            return (BLOB_CODEC_RAW, clone_slice(data));
        }
        rle.push(run as u8);
        rle.push(byte);
        i = i + run;
    }
    if rle.len() < n {
        (BLOB_CODEC_RLE, rle)
    } else {
        (BLOB_CODEC_RAW, clone_slice(data))
    }
}

/// Verified RLE decoder with strict `expected_raw_len` safety bound against decompression bombs.
pub fn decompress_chunk_rle(codec: u8, stored: &[u8], expected_raw_len: usize) -> (out: Option<Vec<u8>>)
    requires
        expected_raw_len <= BLOB_MAX_CHUNK_SIZE,
    ensures
        out.is_some() ==> out.unwrap()@.len() == expected_raw_len,
{
    if codec == BLOB_CODEC_RAW {
        if stored.len() != expected_raw_len {
            return None;
        }
        return Some(clone_slice(stored));
    }
    if codec != BLOB_CODEC_RLE || stored.len() % 2usize != 0usize {
        return None;
    }
    let mut out: Vec<u8> = Vec::with_capacity(expected_raw_len);
    let mut i: usize = 0usize;
    let sn = stored.len();
    while i < sn
        invariant
            0 <= i <= sn,
            sn == stored@.len(),
            sn % 2 == 0,
            i % 2 == 0,
            out@.len() <= expected_raw_len,
        decreases sn - i,
    {
        let run = stored[i] as usize;
        let byte = stored[i + 1];
        if run == 0usize || run > expected_raw_len - out.len() {
            return None;
        }
        let mut k: usize = 0usize;
        while k < run
            invariant
                0 <= k <= run,
                out@.len() + (run - k) <= expected_raw_len,
            decreases run - k,
        {
            out.push(byte);
            k = k + 1;
        }
        i = i + 2;
    }
    if out.len() == expected_raw_len {
        Some(out)
    } else {
        None
    }
}

fn clone_slice(src: &[u8]) -> (dst: Vec<u8>)
    ensures
        dst@.len() == src@.len(),
{
    let n = src.len();
    let mut dst: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0usize;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
            dst@.len() == i,
        decreases n - i,
    {
        dst.push(src[i]);
        i = i + 1;
    }
    dst
}

/// Verified page span helper for blob chunk extents.
pub fn blob_page_span(byte_len: usize) -> (pages: u64)
    requires
        byte_len <= BLOB_MAX_CHUNK_SIZE + 64,
    ensures
        pages >= 1,
{
    if byte_len == 0usize {
        1u64
    } else {
        (((byte_len - 1usize) / PAGE_SIZE) + 1usize) as u64
    }
}

} // verus!

// ============================================================================
// Runtime Blob Extent Store, Content-Addressed Deduplication & Manifest Codec
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlobChunkMeta {
    pub hash: [u8; 32],
    pub page_id: u64,
    pub raw_len: u32,
    pub stored_len: u32,
    pub codec: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlobManifestEntry {
    pub root_hash: [u8; 32],
    pub total_len: u64,
    pub is_str: bool,
    pub refcount: u64,
    pub chunks: Vec<BlobChunkMeta>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlobCatalog {
    pub blobs: HashMap<[u8; 32], BlobManifestEntry>,
    pub chunk_refs: HashMap<[u8; 32], (BlobChunkMeta, u64)>,
    pub quarantine: Vec<(u64, u64, bool)>,
}

impl BlobCatalog {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.blobs.is_empty() && self.chunk_refs.is_empty() && self.quarantine.is_empty()
    }

    /// Store raw bytes as deduplicated BLAKE3-verified chunks into `storage` via `alloc`.
    pub fn put_bytes(
        &mut self,
        bytes: &[u8],
        is_str: bool,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
    ) -> Result<BlobRef, StorageError> {
        let mut cursor = std::io::Cursor::new(bytes);
        self.put_stream(&mut cursor, is_str, alloc, storage)
    }

    /// Stream an arbitrary reader into 256 KiB CAS chunks directly on `storage`.
    pub fn put_stream<R: std::io::Read>(
        &mut self,
        reader: &mut R,
        is_str: bool,
        alloc: &mut PageAlloc,
        storage: &mut dyn Storage,
    ) -> Result<BlobRef, StorageError> {
        let mut prefix16 = Vec::with_capacity(16);
        let mut total_len: u64 = 0;
        let mut chunks_meta: Vec<BlobChunkMeta> = Vec::new();
        let mut root_input = Vec::new();
        let mut buf = vec![0u8; BLOB_DEFAULT_CHUNK_SIZE];

        loop {
            let mut filled = 0usize;
            while filled < buf.len() {
                let n = reader.read(&mut buf[filled..]).map_err(|e| StorageError::Io(e.to_string()))?;
                if n == 0 {
                    break;
                }
                filled += n;
            }
            if filled == 0 {
                break;
            }
            let raw_slice = &buf[..filled];
            if prefix16.len() < 16 {
                let take = (16 - prefix16.len()).min(raw_slice.len());
                prefix16.extend_from_slice(&raw_slice[..take]);
            }
            total_len += filled as u64;
            let chash = blake3_hash(raw_slice);
            root_input.extend_from_slice(&chash);

            if let Some((existing_meta, cnt)) = self.chunk_refs.get_mut(&chash) {
                *cnt += 1;
                chunks_meta.push(existing_meta.clone());
            } else {
                let (codec, stored_bytes) = compress_chunk_rle(raw_slice);
                // Frame on disk: [magic: 4 "SLBC"][codec: 1][raw_len: 4][stored_len: 4][payload][blake3: 32]
                let mut frame = Vec::with_capacity(13 + stored_bytes.len() + 32);
                frame.extend_from_slice(b"SLBC");
                frame.push(codec);
                frame.extend_from_slice(&(filled as u32).to_le_bytes());
                frame.extend_from_slice(&(stored_bytes.len() as u32).to_le_bytes());
                frame.extend_from_slice(&stored_bytes);
                let frame_digest = blake3_hash(&frame);
                frame.extend_from_slice(&frame_digest);

                let span = ((frame.len() + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
                let page_id = alloc.alloc_pages(span);
                storage.write_pages_contiguous(page_id, &frame)?;

                let meta = BlobChunkMeta {
                    hash: chash,
                    page_id,
                    raw_len: filled as u32,
                    stored_len: stored_bytes.len() as u32,
                    codec,
                };
                self.chunk_refs.insert(chash, (meta.clone(), 1));
                chunks_meta.push(meta);
            }
        }

        // Include is_str domain tag in root hash? Keep pure content hash of chunks + total_len
        // so identical byte payloads deduplicate cleanly; store `is_str` on `BlobRef`.
        root_input.extend_from_slice(&total_len.to_le_bytes());
        let root_hash = blake3_hash(&root_input);
        let rank = if is_str { RANK_STR } else { RANK_BIN };
        let k16: CollationKey16 = if total_len <= 14 {
            encode_bytes_key16(rank, &prefix16)
        } else {
            let mut k = encode_bytes_key16(rank, &prefix16);
            k.bytes[15] = 15u8;
            k
        };
        let chunk_count = chunks_meta.len() as u64;

        if let Some(existing_blob) = self.blobs.get_mut(&root_hash) {
            // Blob content already existed: release the chunk increments we just added
            // because we only store chunks once per unique root_hash entry.
            for cm in &chunks_meta {
                if let Some((_, cnt)) = self.chunk_refs.get_mut(&cm.hash) {
                    if *cnt > 1 {
                        *cnt -= 1;
                    }
                }
            }
            existing_blob.refcount += 1;
        } else {
            self.blobs.insert(
                root_hash,
                BlobManifestEntry {
                    root_hash,
                    total_len,
                    is_str,
                    refcount: 1,
                    chunks: chunks_meta,
                },
            );
        }

        Ok(BlobRef {
            is_str,
            total_len,
            chunk_count,
            root_hash,
            key16: k16.bytes,
        })
    }

    pub fn inc_ref(&mut self, root_hash: &[u8; 32]) {
        if let Some(ent) = self.blobs.get_mut(root_hash) {
            ent.refcount += 1;
        }
    }

    /// Decrement blob refcount; if zero, release chunk refcounts and move dead chunks
    /// into two-generation quarantine (`secure_wipe` flagged for `retract_secure`).
    pub fn dec_ref(&mut self, root_hash: &[u8; 32], secure_wipe: bool) {
        let remove_entry = if let Some(ent) = self.blobs.get_mut(root_hash) {
            if ent.refcount > 1 {
                ent.refcount -= 1;
                false
            } else {
                true
            }
        } else {
            false
        };
        if remove_entry {
            if let Some(ent) = self.blobs.remove(root_hash) {
                for cm in ent.chunks {
                    let drop_chunk = if let Some((_, cnt)) = self.chunk_refs.get_mut(&cm.hash) {
                        if *cnt > 1 {
                            *cnt -= 1;
                            false
                        } else {
                            true
                        }
                    } else {
                        false
                    };
                    if drop_chunk {
                        self.chunk_refs.remove(&cm.hash);
                        let frame_len = 13usize + (cm.stored_len as usize) + 32usize;
                        let span = ((frame_len + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
                        self.quarantine.push((cm.page_id, span, secure_wipe));
                    }
                }
            }
        }
    }

    pub fn read_chunk(storage: &dyn Storage, cm: &BlobChunkMeta) -> Result<Vec<u8>, StorageError> {
        let frame_len = 13usize + (cm.stored_len as usize) + 32usize;
        let frame = storage.read_pages_contiguous(cm.page_id, frame_len)?;
        if frame.len() != frame_len || &frame[0..4] != b"SLBC" {
            return Err(StorageError::ChecksumMismatch);
        }
        let payload = &frame[..frame_len - 32];
        if blake3_hash(payload) != frame[frame_len - 32..] {
            return Err(StorageError::ChecksumMismatch);
        }
        let codec = frame[4];
        let raw_len = u32::from_le_bytes(frame[5..9].try_into().unwrap()) as usize;
        let stored_len = u32::from_le_bytes(frame[9..13].try_into().unwrap()) as usize;
        if codec != cm.codec || raw_len != cm.raw_len as usize || stored_len != cm.stored_len as usize {
            return Err(StorageError::ChecksumMismatch);
        }
        let raw = decompress_chunk_rle(codec, &frame[13..13 + stored_len], raw_len)
            .ok_or(StorageError::ChecksumMismatch)?;
        if blake3_hash(&raw) != cm.hash {
            return Err(StorageError::ChecksumMismatch);
        }
        Ok(raw)
    }

    pub fn read_range(
        &self,
        storage: &dyn Storage,
        root_hash: &[u8; 32],
        offset: u64,
        len: usize,
    ) -> Result<Vec<u8>, StorageError> {
        let ent = self.blobs.get(root_hash).ok_or(StorageError::ChecksumMismatch)?;
        if offset >= ent.total_len || len == 0 {
            return Ok(Vec::new());
        }
        let chunk_lens: Vec<u64> = ent.chunks.iter().map(|c| c.raw_len as u64).collect();
        let plans = plan_chunk_ranges(offset, len, &chunk_lens);
        let mut out = Vec::with_capacity(len.min((ent.total_len - offset) as usize));
        for p in plans {
            let raw = Self::read_chunk(storage, &ent.chunks[p.chunk_idx])?;
            out.extend_from_slice(&raw[p.in_chunk_off..p.in_chunk_off + p.copy_len]);
        }
        Ok(out)
    }

    pub fn read_all(
        &self,
        storage: &dyn Storage,
        root_hash: &[u8; 32],
    ) -> Result<Vec<u8>, StorageError> {
        let ent = self.blobs.get(root_hash).ok_or(StorageError::ChecksumMismatch)?;
        self.read_range(storage, root_hash, 0, ent.total_len as usize)
    }

    pub fn verify_all(&self, storage: &dyn Storage) -> Result<(), StorageError> {
        for (cm, _) in self.chunk_refs.values() {
            let _ = Self::read_chunk(storage, cm)?;
        }
        Ok(())
    }

    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        let mut blobs: Vec<&BlobManifestEntry> = self.blobs.values().collect();
        blobs.sort_by_key(|b| b.root_hash);
        out.extend_from_slice(&(blobs.len() as u32).to_le_bytes());
        for b in blobs {
            out.extend_from_slice(&b.root_hash);
            out.extend_from_slice(&b.total_len.to_le_bytes());
            out.push(if b.is_str { 1 } else { 0 });
            out.extend_from_slice(&b.refcount.to_le_bytes());
            out.extend_from_slice(&(b.chunks.len() as u32).to_le_bytes());
            for c in &b.chunks {
                out.extend_from_slice(&c.hash);
                out.extend_from_slice(&c.page_id.to_le_bytes());
                out.extend_from_slice(&c.raw_len.to_le_bytes());
                out.extend_from_slice(&c.stored_len.to_le_bytes());
                out.push(c.codec);
            }
        }
        out.extend_from_slice(&(self.quarantine.len() as u32).to_le_bytes());
        for &(p, s, w) in &self.quarantine {
            out.extend_from_slice(&p.to_le_bytes());
            out.extend_from_slice(&s.to_le_bytes());
            out.push(if w { 1 } else { 0 });
        }
        out
    }

    pub fn decode_bytes(data: &[u8]) -> Option<Self> {
        if data.len() < 8 {
            return None;
        }
        let mut off = 0usize;
        let nb = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?) as usize;
        off += 4;
        let mut cat = BlobCatalog::new();
        for _ in 0..nb {
            let root_hash: [u8; 32] = data.get(off..off + 32)?.try_into().ok()?;
            off += 32;
            let total_len = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;
            let is_str = *data.get(off)? != 0;
            off += 1;
            let refcount = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;
            let nc = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?) as usize;
            off += 4;
            let mut chunks = Vec::with_capacity(nc);
            for _ in 0..nc {
                let hash: [u8; 32] = data.get(off..off + 32)?.try_into().ok()?;
                off += 32;
                let page_id = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
                off += 8;
                let raw_len = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?);
                off += 4;
                let stored_len = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?);
                off += 4;
                let codec = *data.get(off)?;
                off += 1;
                let cm = BlobChunkMeta {
                    hash,
                    page_id,
                    raw_len,
                    stored_len,
                    codec,
                };
                if let Some((_, cnt)) = cat.chunk_refs.get_mut(&hash) {
                    *cnt += 1;
                } else {
                    cat.chunk_refs.insert(hash, (cm.clone(), 1));
                }
                chunks.push(cm);
            }
            cat.blobs.insert(
                root_hash,
                BlobManifestEntry {
                    root_hash,
                    total_len,
                    is_str,
                    refcount,
                    chunks,
                },
            );
        }
        let nq = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?) as usize;
        off += 4;
        for _ in 0..nq {
            let p = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;
            let s = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;
            let w = *data.get(off)? != 0;
            off += 1;
            cat.quarantine.push((p, s, w));
        }
        if off != data.len() {
            return None;
        }
        Some(cat)
    }
}

/// Allocate a `BlobRef` `KIND_EXT` node inside `store.arena` (10 words = 80 bytes).
pub fn alloc_blob_ref_in_store(store: &mut StrataStore, r: &BlobRef) -> Option<Val64> {
    let words = encode_blob_ref_words(r);
    if store.arena.len() + 1 + BLOB_REF_PAYLOAD_WORDS > usize::MAX {
        return None;
    }
    let addr = store.arena.alloc_words(1 + BLOB_REF_PAYLOAD_WORDS);
    store.arena.write_word_mutable(addr, pack_header(KIND_EXT, 0u8, BLOB_REF_PAYLOAD_WORDS as u64));
    for (i, &w) in words.iter().enumerate() {
        store.arena.write_word_mutable(addr + 1 + i, w);
    }
    make_rel_ref(KIND_EXT, 0usize, addr)
}

/// Read a `BlobRef` directly from `store` if `val` is a `KIND_EXT` `BlobRef`.
pub fn read_blob_ref_from_arena(arena: &strata::arena::Arena, slot_base: usize, val: Val64) -> Option<BlobRef> {
    if val_tag(val) != ValTag::Ref44 {
        return None;
    }
    let (kind, rel) = decode_ref44(val);
    if kind != KIND_EXT {
        return None;
    }
    let addr = resolve_rel_addr(slot_base, rel, arena.len(), false)?;
    if addr + 1 + BLOB_REF_PAYLOAD_WORDS > arena.len() {
        return None;
    }
    let hdr = arena.read_word(addr);
    if header_kind(hdr) != KIND_EXT || header_len(hdr) != BLOB_REF_PAYLOAD_WORDS as u64 {
        return None;
    }
    let mut words = [0u64; 9];
    for i in 0..9 {
        words[i] = arena.read_word(addr + 1 + i);
    }
    decode_blob_ref_words(&words)
}
