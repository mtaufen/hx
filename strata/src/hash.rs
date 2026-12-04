use vstd::prelude::*;

verus! {

// ============================================================================
// Canonical Hashing: Pure Verified XXH32 (HAMT routing) & BLAKE3 (Merkle DAG)
// ============================================================================

// ---- Standard XXH32 (canonical 32-bit key hash for 16-way HAMT) ----

const XXH_PRIME1: u32 = 0x9E3779B1u32;
const XXH_PRIME2: u32 = 0x85EBCA77u32;
const XXH_PRIME3: u32 = 0xC2B2AE3Du32;
const XXH_PRIME4: u32 = 0x27D4EB2Fu32;
const XXH_PRIME5: u32 = 0x165667B1u32;

#[inline(always)]
fn read_u32_le(data: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= data@.len(),
{
    let b0 = data[off] as u32;
    let b1 = data[off + 1] as u32;
    let b2 = data[off + 2] as u32;
    let b3 = data[off + 3] as u32;
    b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32)
}

#[inline(always)]
fn rotl32(x: u32, r: u32) -> (v: u32)
    requires 0 < r && r < 32,
{
    (x << r) | (x >> (32u32 - r))
}

#[inline(always)]
fn rotr32(x: u32, r: u32) -> (v: u32)
    requires 0 < r && r < 32,
{
    (x >> r) | (x << (32u32 - r))
}

#[inline(always)]
fn xxh32_round(acc: u32, input: u32) -> u32 {
    let a = acc.wrapping_add(input.wrapping_mul(XXH_PRIME2));
    rotl32(a, 13u32).wrapping_mul(XXH_PRIME1)
}

pub fn xxh32(data: &[u8], seed: u32) -> u32 {
    let len = data.len();
    let mut i: usize = 0;
    let mut h32: u32;

    if len >= 16 {
        let mut v1 = seed.wrapping_add(XXH_PRIME1).wrapping_add(XXH_PRIME2);
        let mut v2 = seed.wrapping_add(XXH_PRIME2);
        let mut v3 = seed;
        let mut v4 = seed.wrapping_sub(XXH_PRIME1);

        let limit = len - 16;
        while i <= limit
            invariant
                len == data@.len(),
                len >= 16,
                i <= len,
                limit == len - 16,
            decreases len - i,
        {
            v1 = xxh32_round(v1, read_u32_le(data, i));
            v2 = xxh32_round(v2, read_u32_le(data, i + 4));
            v3 = xxh32_round(v3, read_u32_le(data, i + 8));
            v4 = xxh32_round(v4, read_u32_le(data, i + 12));
            i = i + 16;
        }

        h32 = rotl32(v1, 1u32)
            .wrapping_add(rotl32(v2, 7u32))
            .wrapping_add(rotl32(v3, 12u32))
            .wrapping_add(rotl32(v4, 18u32));
    } else {
        h32 = seed.wrapping_add(XXH_PRIME5);
    }

    #[cfg_attr(verus_keep_ghost, verifier::truncate)]
    let len32 = len as u32;
    h32 = h32.wrapping_add(len32);

    while len - i >= 4
        invariant
            len == data@.len(),
            i <= len,
        decreases len - i,
    {
        h32 = h32.wrapping_add(read_u32_le(data, i).wrapping_mul(XXH_PRIME3));
        h32 = rotl32(h32, 17u32).wrapping_mul(XXH_PRIME4);
        i = i + 4;
    }

    while i < len
        invariant
            len == data@.len(),
            i <= len,
        decreases len - i,
    {
        h32 = h32.wrapping_add((data[i] as u32).wrapping_mul(XXH_PRIME5));
        h32 = rotl32(h32, 11u32).wrapping_mul(XXH_PRIME1);
        i = i + 1;
    }

    h32 = h32 ^ (h32 >> 15u32);
    h32 = h32.wrapping_mul(XXH_PRIME2);
    h32 = h32 ^ (h32 >> 13u32);
    h32 = h32.wrapping_mul(XXH_PRIME3);
    h32 = h32 ^ (h32 >> 16u32);
    h32
}

// ---- Standard BLAKE3 (256-bit cryptographic Merkle hash) ----

pub type Digest32 = [u8; 32];

const BLAKE3_IV: [u32; 8] = [
    0x6A09E667u32, 0xBB67AE85u32, 0x3C6EF372u32, 0xA54FF53Au32,
    0x510E527Fu32, 0x9B05688Cu32, 0x1F83D9ABu32, 0x5BE0CD19u32,
];

const CHUNK_START: u32 = 1u32;
const CHUNK_END: u32 = 2u32;
const PARENT: u32 = 4u32;
const ROOT: u32 = 8u32;

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

#[inline(always)]
fn blake3_g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32)
    requires
        a < 16 && b < 16 && c < 16 && d < 16,
{
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
    s[d] = rotr32(s[d] ^ s[a], 16u32);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotr32(s[b] ^ s[c], 12u32);
    s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
    s[d] = rotr32(s[d] ^ s[a], 8u32);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = rotr32(s[b] ^ s[c], 7u32);
}

fn blake3_round(s: &mut [u32; 16], m: &[u32; 16]) {
    blake3_g(s, 0, 4, 8, 12, m[0], m[1]);
    blake3_g(s, 1, 5, 9, 13, m[2], m[3]);
    blake3_g(s, 2, 6, 10, 14, m[4], m[5]);
    blake3_g(s, 3, 7, 11, 15, m[6], m[7]);
    blake3_g(s, 0, 5, 10, 15, m[8], m[9]);
    blake3_g(s, 1, 6, 11, 12, m[10], m[11]);
    blake3_g(s, 2, 7, 8, 13, m[12], m[13]);
    blake3_g(s, 3, 4, 9, 14, m[14], m[15]);
}

fn blake3_permute(m: &mut [u32; 16]) {
    // MSG_PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
    let t = *m;
    m[0] = t[2];
    m[1] = t[6];
    m[2] = t[3];
    m[3] = t[10];
    m[4] = t[7];
    m[5] = t[0];
    m[6] = t[4];
    m[7] = t[13];
    m[8] = t[1];
    m[9] = t[11];
    m[10] = t[12];
    m[11] = t[5];
    m[12] = t[9];
    m[13] = t[14];
    m[14] = t[15];
    m[15] = t[8];
}

fn blake3_compress(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let mut state: [u32; 16] = [
        cv[0], cv[1], cv[2], cv[3],
        cv[4], cv[5], cv[6], cv[7],
        BLAKE3_IV[0], BLAKE3_IV[1], BLAKE3_IV[2], BLAKE3_IV[3],
        (counter & 0xFFFF_FFFFu64) as u32,
        ((counter >> 32u64) & 0xFFFF_FFFFu64) as u32,
        block_len,
        flags,
    ];
    let mut m = *block_words;
    let mut r: usize = 0;
    while r < 7
        invariant r <= 7,
        decreases 7 - r,
    {
        blake3_round(&mut state, &m);
        if r < 6 {
            blake3_permute(&mut m);
        }
        r = r + 1;
    }
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8,
        decreases 8 - i,
    {
        state[i] = state[i] ^ state[i + 8];
        state[i + 8] = state[i + 8] ^ cv[i];
        i = i + 1;
    }
    state
}

fn words_from_padded_64(padded: &[u8; 64]) -> [u32; 16] {
    let mut words: [u32; 16] = [0u32; 16];
    let mut w: usize = 0;
    while w < 16
        invariant w <= 16,
        decreases 16 - w,
    {
        let off = w * 4;
        let b0 = padded[off] as u32;
        let b1 = padded[off + 1] as u32;
        let b2 = padded[off + 2] as u32;
        let b3 = padded[off + 3] as u32;
        words[w] = b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32);
        w = w + 1;
    }
    words
}

fn words_from_block_padded(block: &[u8]) -> [u32; 16]
    requires block@.len() <= 64,
{
    let mut padded: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < block.len()
        invariant i <= block@.len() && block@.len() <= 64,
        decreases block@.len() - i,
    {
        padded[i] = block[i];
        i = i + 1;
    }
    words_from_padded_64(&padded)
}

fn first8(s: &[u32; 16]) -> [u32; 8] {
    [s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]
}

fn cv_to_bytes(cv: &[u32; 8]) -> Digest32 {
    let mut out: [u8; 32] = [0u8; 32];
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8,
        decreases 8 - i,
    {
        let w = cv[i];
        out[i * 4] = (w & 0xFFu32) as u8;
        out[i * 4 + 1] = ((w >> 8u32) & 0xFFu32) as u8;
        out[i * 4 + 2] = ((w >> 16u32) & 0xFFu32) as u8;
        out[i * 4 + 3] = ((w >> 24u32) & 0xFFu32) as u8;
        i = i + 1;
    }
    out
}

fn parent_cv(left: &[u32; 8], right: &[u32; 8], key: &[u32; 8], is_root: bool) -> [u32; 8] {
    let block: [u32; 16] = [
        left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
        right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7],
    ];
    let flags = PARENT | (if is_root { ROOT } else { 0u32 });
    let out = blake3_compress(key, &block, 0u64, 64u32, flags);
    first8(&out)
}

fn compress_chunk(data: &[u8], start: usize, end: usize, chunk_counter: u64, is_single_root: bool) -> [u32; 8]
    requires
        start <= end && end <= data@.len(),
        end - start <= CHUNK_LEN,
{
    let mut cv = BLAKE3_IV;
    let total = end - start;
    if total == 0 {
        let empty_words = [0u32; 16];
        let flags = CHUNK_START | CHUNK_END | (if is_single_root { ROOT } else { 0u32 });
        let out = blake3_compress(&cv, &empty_words, chunk_counter, 0u32, flags);
        return first8(&out);
    }

    let mut pos: usize = 0;
    while pos < total
        invariant
            pos <= total,
            start <= end && end <= data@.len(),
            total == end - start,
        decreases total - pos,
    {
        let rem = total - pos;
        let blen = if rem > BLOCK_LEN { BLOCK_LEN } else { rem };
        let is_first = pos == 0;
        let is_last = pos + blen == total;

        let mut padded: [u8; 64] = [0u8; 64];
        let mut k: usize = 0;
        while k < blen
            invariant
                k <= blen && blen <= 64,
                pos + blen <= total,
                total == end - start,
                start <= end && end <= data@.len(),
            decreases blen - k,
        {
            padded[k] = data[start + pos + k];
            k = k + 1;
        }
        let words = words_from_padded_64(&padded);
        let mut flags: u32 = 0u32;
        if is_first { flags = flags | CHUNK_START; }
        if is_last { flags = flags | CHUNK_END; }
        if is_last && is_single_root { flags = flags | ROOT; }
        let out = blake3_compress(&cv, &words, chunk_counter, blen as u32, flags);
        cv = first8(&out);
        pos = pos + blen;
    }
    cv
}

pub fn blake3_hash(data: &[u8]) -> Digest32 {
    let len = data.len();
    if len <= CHUNK_LEN {
        let cv = compress_chunk(data, 0, len, 0u64, true);
        return cv_to_bytes(&cv);
    }

    // Standard BLAKE3 Merkle stack for >1024 bytes
    let mut cv_stack: Vec<[u32; 8]> = Vec::new();
    let mut chunk_counter: u64 = 0;
    let mut offset: usize = 0;

    while offset < len
        invariant
            len == data@.len(),
            offset <= len,
            chunk_counter <= offset as u64,
            offset < len ==> offset < usize::MAX,
        decreases len - offset,
    {
        let rem = len - offset;
        let clen = if rem > CHUNK_LEN { CHUNK_LEN } else { rem };
        let is_last_chunk = offset + clen == len;

        // If this is the final chunk, merge pending stack CVs only down to root at end
        let mut new_cv = compress_chunk(data, offset, offset + clen, chunk_counter, false);

        if !is_last_chunk {
            let mut total_chunks = chunk_counter + 1u64;
            while (total_chunks & 1u64) == 0u64 && cv_stack.len() > 0
                invariant total_chunks >= 1,
                decreases cv_stack@.len(),
            {
                assert((total_chunks >> 1u64) >= 1u64) by (bit_vector)
                    requires total_chunks >= 1u64, (total_chunks & 1u64) == 0u64;
                let left = cv_stack.pop().unwrap();
                new_cv = parent_cv(&left, &new_cv, &BLAKE3_IV, false);
                total_chunks = total_chunks >> 1u64;
            }
            cv_stack.push(new_cv);
        } else {
            while cv_stack.len() > 1
                decreases cv_stack@.len(),
            {
                let left = cv_stack.pop().unwrap();
                new_cv = parent_cv(&left, &new_cv, &BLAKE3_IV, false);
            }
            if cv_stack.len() == 1 {
                let left = cv_stack.pop().unwrap();
                new_cv = parent_cv(&left, &new_cv, &BLAKE3_IV, true);
            }
        }

        chunk_counter = chunk_counter + 1u64;
        offset = offset + clen;
        if is_last_chunk {
            return cv_to_bytes(&new_cv);
        }
    }
    [0u8; 32]
}

/// Domain-separated canonical Merkle node hash: BLAKE3(tag || payload)
pub fn blake3_domain_hash(domain_tag: u8, payload: &[u8]) -> Digest32
    requires payload@.len() < usize::MAX,
{
    if payload.len() <= 63 {
        let mut padded: [u8; 64] = [0u8; 64];
        padded[0] = domain_tag;
        let mut i: usize = 0;
        while i < payload.len()
            invariant i <= payload@.len() && payload@.len() <= 63,
            decreases payload@.len() - i,
        {
            padded[1 + i] = payload[i];
            i = i + 1;
        }
        let words = words_from_padded_64(&padded);
        let blen = (1 + payload.len()) as u32;
        let out = blake3_compress(&BLAKE3_IV, &words, 0u64, blen, CHUNK_START | CHUNK_END | ROOT);
        let cv = first8(&out);
        return cv_to_bytes(&cv);
    }
    let mut buf: Vec<u8> = Vec::with_capacity(payload.len() + 1);
    buf.push(domain_tag);
    let mut i: usize = 0;
    while i < payload.len()
        invariant i <= payload@.len(),
        decreases payload@.len() - i,
    {
        buf.push(payload[i]);
        i = i + 1;
    }
    blake3_hash(buf.as_slice())
}

/// Zero-allocation BLAKE3 domain hash for a single 8-byte LE u64 payload.
pub fn blake3_domain_hash_u64(domain_tag: u8, v: u64) -> Digest32 {
    let mut padded: [u8; 64] = [0u8; 64];
    padded[0] = domain_tag;
    let mut k: usize = 0;
    while k < 8
        invariant k <= 8,
        decreases 8 - k,
    {
        let shift = (k * 8) as u64;
        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
        let b = ((v >> shift) & 0xFFu64) as u8;
        padded[1 + k] = b;
        k = k + 1;
    }
    let words = words_from_padded_64(&padded);
    let out = blake3_compress(&BLAKE3_IV, &words, 0u64, 9u32, CHUNK_START | CHUNK_END | ROOT);
    let cv = first8(&out);
    cv_to_bytes(&cv)
}

/// Zero-allocation BLAKE3 domain hash for an inline <= 6 byte payload.
pub fn blake3_domain_hash_inline6(domain_tag: u8, tmp: &[u8; 6], len: usize) -> Digest32
    requires len <= 6,
{
    let mut padded: [u8; 64] = [0u8; 64];
    padded[0] = domain_tag;
    let mut i: usize = 0;
    while i < len
        invariant i <= len && len <= 6,
        decreases len - i,
    {
        padded[1 + i] = tmp[i];
        i = i + 1;
    }
    let words = words_from_padded_64(&padded);
    let out = blake3_compress(&BLAKE3_IV, &words, 0u64, (1 + len) as u32, CHUNK_START | CHUNK_END | ROOT);
    let cv = first8(&out);
    cv_to_bytes(&cv)
}

/// Verified pure-Rust streaming BLAKE3 hasher (matches standard BLAKE3 bit-for-bit).
pub struct PureBlake3Hasher {
    cv_stack: Vec<[u32; 8]>,
    chunk_cv: [u32; 8],
    chunk_counter: u64,
    chunk_bytes: usize,
    block_buf: [u8; 64],
    block_len: usize,
    blocks_compressed: usize,
}

impl PureBlake3Hasher {
    pub closed spec fn wf(&self) -> bool {
        self.block_len <= 64 && self.chunk_bytes <= CHUNK_LEN
    }

    pub fn new() -> (h: Self)
        ensures h.wf(),
    {
        PureBlake3Hasher {
            cv_stack: Vec::new(),
            chunk_cv: BLAKE3_IV,
            chunk_counter: 0u64,
            chunk_bytes: 0usize,
            block_buf: [0u8; 64],
            block_len: 0usize,
            blocks_compressed: 0usize,
        }
    }

    fn compress_current_block(&mut self, flags_extra: u32)
        requires
            old(self).block_len <= 64,
            old(self).chunk_bytes <= CHUNK_LEN,
        ensures
            final(self).block_len == 0usize,
            final(self).chunk_bytes == old(self).chunk_bytes,
            final(self).cv_stack@ == old(self).cv_stack@,
            final(self).chunk_counter == old(self).chunk_counter,
            final(self).blocks_compressed >= old(self).blocks_compressed,
    {
        let mut padded = self.block_buf;
        let mut z = self.block_len;
        while z < 64
            invariant z <= 64,
            decreases 64 - z,
        {
            padded[z] = 0u8;
            z = z + 1;
        }
        let words = words_from_padded_64(&padded);
        let mut flags = flags_extra;
        if self.blocks_compressed == 0 {
            flags = flags | CHUNK_START;
        }
        let out = blake3_compress(&self.chunk_cv, &words, self.chunk_counter, self.block_len as u32, flags);
        self.chunk_cv = first8(&out);
        if self.blocks_compressed < usize::MAX {
            self.blocks_compressed = self.blocks_compressed + 1;
        }
        self.block_len = 0;
    }

    fn push_completed_chunk(&mut self, cv: [u32; 8])
        ensures
            final(self).chunk_bytes == 0usize,
            final(self).block_len == 0usize,
            final(self).blocks_compressed == 0usize,
    {
        let mut total_chunks = if self.chunk_counter < u64::MAX { self.chunk_counter + 1u64 } else { 1u64 };
        let mut new_cv = cv;
        while (total_chunks & 1u64) == 0u64 && self.cv_stack.len() > 0
            invariant total_chunks >= 1,
            decreases self.cv_stack@.len(),
        {
            assert((total_chunks >> 1u64) >= 1u64) by (bit_vector)
                requires total_chunks >= 1u64, (total_chunks & 1u64) == 0u64;
            let left = self.cv_stack.pop().unwrap();
            new_cv = parent_cv(&left, &new_cv, &BLAKE3_IV, false);
            total_chunks = total_chunks >> 1u64;
        }
        self.cv_stack.push(new_cv);
        if self.chunk_counter < u64::MAX {
            self.chunk_counter = self.chunk_counter + 1u64;
        }
        self.chunk_cv = BLAKE3_IV;
        self.chunk_bytes = 0usize;
        self.block_len = 0usize;
        self.blocks_compressed = 0usize;
    }

    pub fn update_u8(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.chunk_bytes == CHUNK_LEN {
            self.compress_current_block(CHUNK_END);
            let done_cv = self.chunk_cv;
            self.push_completed_chunk(done_cv);
        } else if self.block_len == 64 {
            self.compress_current_block(0u32);
        }
        self.block_buf[self.block_len] = b;
        self.block_len = self.block_len + 1;
        self.chunk_bytes = self.chunk_bytes + 1;
    }

    pub fn update(&mut self, data: &[u8])
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut i: usize = 0;
        let n = data.len();
        while i < n
            invariant
                n == data@.len(),
                i <= n,
                self.wf(),
            decreases n - i,
        {
            self.update_u8(data[i]);
            i = i + 1;
        }
    }

    pub fn update_u16_le(&mut self, v: u16)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
        let b0 = (v & 0xFFu16) as u8;
        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
        let b1 = ((v >> 8u16) & 0xFFu16) as u8;
        self.update_u8(b0);
        self.update_u8(b1);
    }

    pub fn update_u64_le(&mut self, v: u64)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut k: usize = 0;
        while k < 8
            invariant
                k <= 8,
                self.wf(),
            decreases 8 - k,
        {
            let shift = (k * 8) as u64;
            #[cfg_attr(verus_keep_ghost, verifier::truncate)]
            let b = ((v >> shift) & 0xFFu64) as u8;
            self.update_u8(b);
            k = k + 1;
        }
    }

    pub fn finalize(&self) -> Digest32
        requires self.wf(),
    {
        let mut padded = self.block_buf;
        let mut z = self.block_len;
        while z < 64
            invariant z <= 64,
            decreases 64 - z,
        {
            padded[z] = 0u8;
            z = z + 1;
        }
        let words = words_from_padded_64(&padded);
        let mut flags = CHUNK_END;
        if self.blocks_compressed == 0 {
            flags = flags | CHUNK_START;
        }
        let has_stack = self.cv_stack.len() > 0;
        if !has_stack {
            flags = flags | ROOT;
        }
        let out = blake3_compress(&self.chunk_cv, &words, self.chunk_counter, self.block_len as u32, flags);
        let mut new_cv = first8(&out);
        if !has_stack {
            return cv_to_bytes(&new_cv);
        }
        let mut idx = self.cv_stack.len();
        while idx > 1
            invariant idx <= self.cv_stack@.len(),
            decreases idx,
        {
            idx = idx - 1;
            let left = self.cv_stack[idx];
            new_cv = parent_cv(&left, &new_cv, &BLAKE3_IV, false);
        }
        let left0 = self.cv_stack[0];
        new_cv = parent_cv(&left0, &new_cv, &BLAKE3_IV, true);
        cv_to_bytes(&new_cv)
    }
}

/// Public fast BLAKE3 hasher:
/// - In normal runtime builds with `simd-blake3` enabled, delegates to hardware-accelerated `blake3::Hasher`.
/// - During Verus verification (`verus_keep_ghost`) or `--no-default-features`, executes the verified `PureBlake3Hasher`.
#[verifier::external_body]
pub struct FastBlake3Hasher {
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    inner: PureBlake3Hasher,
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    inner: blake3::Hasher,
}

impl FastBlake3Hasher {
    #[verifier::external_body]
    pub fn new() -> Self {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            return FastBlake3Hasher { inner: blake3::Hasher::new() };
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            FastBlake3Hasher { inner: PureBlake3Hasher::new() }
        }
    }

    #[verifier::external_body]
    pub fn update(&mut self, data: &[u8]) {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            self.inner.update(data);
            return;
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            self.inner.update(data);
        }
    }

    #[verifier::external_body]
    pub fn update_u8(&mut self, b: u8) {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            self.inner.update(&[b]);
            return;
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            self.inner.update_u8(b);
        }
    }

    #[verifier::external_body]
    pub fn update_u16_le(&mut self, v: u16) {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            self.inner.update(&v.to_le_bytes());
            return;
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            self.inner.update_u16_le(v);
        }
    }

    #[verifier::external_body]
    pub fn update_u64_le(&mut self, v: u64) {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            self.inner.update(&v.to_le_bytes());
            return;
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            self.inner.update_u64_le(v);
        }
    }

    #[verifier::external_body]
    pub fn finalize(&self) -> Digest32 {
        #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
        {
            return *self.inner.finalize().as_bytes();
        }
        #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
        {
            self.inner.finalize()
        }
    }
}

#[verifier::external_body]
pub fn fast_blake3_hash(data: &[u8]) -> Digest32 {
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    {
        return *blake3::hash(data).as_bytes();
    }
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    {
        blake3_hash(data)
    }
}

#[verifier::external_body]
pub fn fast_blake3_hash_prefix(data: &[u8], prefix_len: usize) -> Digest32
    requires prefix_len <= data@.len(),
{
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    {
        return *blake3::hash(&data[..prefix_len]).as_bytes();
    }
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    {
        let mut h = PureBlake3Hasher::new();
        let mut i: usize = 0;
        while i < prefix_len {
            h.update_u8(data[i]);
            i = i + 1;
        }
        h.finalize()
    }
}

#[verifier::external_body]
pub fn fast_blake3_domain_hash(domain_tag: u8, payload: &[u8]) -> Digest32
    requires payload@.len() < usize::MAX,
{
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    {
        let mut h = blake3::Hasher::new();
        h.update(&[domain_tag]);
        h.update(payload);
        return *h.finalize().as_bytes();
    }
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    {
        blake3_domain_hash(domain_tag, payload)
    }
}

#[verifier::external_body]
pub fn fast_blake3_domain_hash_u64(domain_tag: u8, v: u64) -> Digest32 {
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    {
        let mut buf = [0u8; 9];
        buf[0] = domain_tag;
        buf[1..9].copy_from_slice(&v.to_le_bytes());
        return *blake3::hash(&buf).as_bytes();
    }
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    {
        blake3_domain_hash_u64(domain_tag, v)
    }
}

#[verifier::external_body]
pub fn fast_blake3_domain_hash_inline6(domain_tag: u8, tmp: &[u8; 6], len: usize) -> Digest32
    requires len <= 6,
{
    #[cfg(all(feature = "simd-blake3", not(verus_keep_ghost)))]
    {
        let mut buf = [0u8; 7];
        buf[0] = domain_tag;
        buf[1..1 + len].copy_from_slice(&tmp[..len]);
        return *blake3::hash(&buf[..1 + len]).as_bytes();
    }
    #[cfg(any(not(feature = "simd-blake3"), verus_keep_ghost))]
    {
        blake3_domain_hash_inline6(domain_tag, tmp, len)
    }
}

} // verus!
