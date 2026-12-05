use vstd::prelude::*;
use strata::hash::blake3_hash;
use crate::collation::{CollationKey16, cmp_key16};

verus! {

// ============================================================================
// Fixed-Size 4KB SoA Cache-Line Sorted Blocks (EAV, AVE, VAE)
// ============================================================================

pub const PAGE_SIZE: usize = 4096;
pub const BLOCK_MAGIC: u32 = 0x534C_4231u32; // "SLB1"

pub const BLOCK_KIND_EAV: u8 = 1u8;
pub const BLOCK_KIND_AVE: u8 = 2u8;
pub const BLOCK_KIND_VAE: u8 = 3u8;

pub const OP_RETRACT: u8 = 0u8;
pub const OP_ASSERT: u8 = 1u8;

pub const CAP_EAV: usize = 192;
pub const CAP_AVE: usize = 108;
pub const CAP_VAE: usize = 192;
pub const EXTENT_MAX_PAGES: usize = 16usize; // 64 KiB physical extent = 16 * 4 KiB seekable sub-blocks

pub fn extent_sub_page(base_page: u64, sub_idx: usize, _block_count: usize) -> (page_id: u64)
    requires
        sub_idx < _block_count,
        _block_count <= EXTENT_MAX_PAGES,
        base_page <= u64::MAX - (EXTENT_MAX_PAGES as u64),
    ensures
        page_id == base_page + (sub_idx as u64),
        page_id < base_page + (_block_count as u64),
{
    base_page + (sub_idx as u64)
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct BlockBloom {
    pub words: [u64; 8],
}

pub fn bloom_hash_u64(x: u64) -> u64 {
    let h1 = x ^ (x >> 30u64);
    let h2 = h1.wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
    let h3 = h2 ^ (h2 >> 27u64);
    let h4 = h3.wrapping_mul(0x94d0_49bb_1331_11ebu64);
    h4 ^ (h4 >> 31u64)
}

pub fn bloom_hash_ak(a: u32, key16: &[u8; 16]) -> u64 {
    let mut k0: u64 = 0u64;
    let mut k1: u64 = 0u64;
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        k0 = k0 | ((key16[i] as u64) << ((i * 8) as u64));
        k1 = k1 | ((key16[8 + i] as u64) << ((i * 8) as u64));
        i = i + 1;
    }
    let ha = bloom_hash_u64((a as u64) ^ 0x9e37_79b9_7f4a_7c15u64);
    let hk0 = bloom_hash_u64(k0 ^ ha);
    bloom_hash_u64(k1 ^ hk0)
}

impl BlockBloom {
    pub fn empty() -> Self {
        BlockBloom { words: [0u64; 8] }
    }

    pub fn insert_hash(&mut self, h: u64) {
        let b0: usize = (h & 511u64) as usize;
        let b1: usize = ((h >> 9u64) & 511u64) as usize;
        let b2: usize = ((h >> 18u64) & 511u64) as usize;
        proof {
            assert((h & 511u64) < 512u64) by (bit_vector);
            assert(((h >> 9u64) & 511u64) < 512u64) by (bit_vector);
            assert(((h >> 18u64) & 511u64) < 512u64) by (bit_vector);
            assert((b0 >> 6usize) < 8usize && (b0 & 63usize) < 64usize) by (bit_vector) requires b0 < 512usize;
            assert((b1 >> 6usize) < 8usize && (b1 & 63usize) < 64usize) by (bit_vector) requires b1 < 512usize;
            assert((b2 >> 6usize) < 8usize && (b2 & 63usize) < 64usize) by (bit_vector) requires b2 < 512usize;
        }
        let w0 = b0 >> 6usize;
        let s0 = (b0 & 63usize) as u64;
        self.words[w0] = self.words[w0] | (1u64 << s0);
        let w1 = b1 >> 6usize;
        let s1 = (b1 & 63usize) as u64;
        self.words[w1] = self.words[w1] | (1u64 << s1);
        let w2 = b2 >> 6usize;
        let s2 = (b2 & 63usize) as u64;
        self.words[w2] = self.words[w2] | (1u64 << s2);
    }

    pub fn may_contain_hash(&self, h: u64) -> bool {
        let b0: usize = (h & 511u64) as usize;
        let b1: usize = ((h >> 9u64) & 511u64) as usize;
        let b2: usize = ((h >> 18u64) & 511u64) as usize;
        proof {
            assert((h & 511u64) < 512u64) by (bit_vector);
            assert(((h >> 9u64) & 511u64) < 512u64) by (bit_vector);
            assert(((h >> 18u64) & 511u64) < 512u64) by (bit_vector);
            assert((b0 >> 6usize) < 8usize && (b0 & 63usize) < 64usize) by (bit_vector) requires b0 < 512usize;
            assert((b1 >> 6usize) < 8usize && (b1 & 63usize) < 64usize) by (bit_vector) requires b1 < 512usize;
            assert((b2 >> 6usize) < 8usize && (b2 & 63usize) < 64usize) by (bit_vector) requires b2 < 512usize;
        }
        let w0 = b0 >> 6usize;
        let s0 = (b0 & 63usize) as u64;
        let w1 = b1 >> 6usize;
        let s1 = (b1 & 63usize) as u64;
        let w2 = b2 >> 6usize;
        let s2 = (b2 & 63usize) as u64;
        ((self.words[w0] >> s0) & 1u64) != 0u64
            && ((self.words[w1] >> s1) & 1u64) != 0u64
            && ((self.words[w2] >> s2) & 1u64) != 0u64
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct EavEntry {
    pub e: u64,
    pub a: u32,
    pub v: u64,
    pub op: u8,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct AveEntry {
    pub a: u32,
    pub key16: CollationKey16,
    pub e: u64,
    pub v: u64,
    pub op: u8,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct VaeEntry {
    pub v_ref: u64,
    pub a: u32,
    pub e: u64,
    pub op: u8,
}

pub open spec fn spec_eav_lt(x: EavEntry, y: EavEntry) -> bool {
    x.e < y.e || (x.e == y.e && (x.a < y.a || (x.a == y.a && x.v < y.v)))
}

pub open spec fn spec_eav_le(x: EavEntry, y: EavEntry) -> bool {
    x.e < y.e || (x.e == y.e && (x.a < y.a || (x.a == y.a && x.v <= y.v)))
}

pub fn cmp_eav_key(e1: u64, a1: u32, v1: u64, e2: u64, a2: u32, v2: u64) -> (ord: i8)
    ensures
        ord == -1 || ord == 0 || ord == 1,
        (ord == -1) <==> (e1 < e2 || (e1 == e2 && (a1 < a2 || (a1 == a2 && v1 < v2)))),
        (ord == 0) <==> (e1 == e2 && a1 == a2 && v1 == v2),
        (ord == 1) <==> (e1 > e2 || (e1 == e2 && (a1 > a2 || (a1 == a2 && v1 > v2)))),
{
    if e1 < e2 { -1 }
    else if e1 > e2 { 1 }
    else if a1 < a2 { -1 }
    else if a1 > a2 { 1 }
    else if v1 < v2 { -1 }
    else if v1 > v2 { 1 }
    else { 0 }
}

pub fn cmp_vae_key(vr1: u64, a1: u32, e1: u64, vr2: u64, a2: u32, e2: u64) -> (ord: i8)
    ensures
        ord == -1 || ord == 0 || ord == 1,
        (ord == -1) <==> (vr1 < vr2 || (vr1 == vr2 && (a1 < a2 || (a1 == a2 && e1 < e2)))),
        (ord == 0) <==> (vr1 == vr2 && a1 == a2 && e1 == e2),
        (ord == 1) <==> (vr1 > vr2 || (vr1 == vr2 && (a1 > a2 || (a1 == a2 && e1 > e2)))),
{
    if vr1 < vr2 { -1 }
    else if vr1 > vr2 { 1 }
    else if a1 < a2 { -1 }
    else if a1 > a2 { 1 }
    else if e1 < e2 { -1 }
    else if e1 > e2 { 1 }
    else { 0 }
}

pub fn cmp_ave_key(
    a1: u32, k1: &CollationKey16, e1: u64, v1: u64,
    a2: u32, k2: &CollationKey16, e2: u64, v2: u64,
) -> (ord: i8)
    ensures
        ord == -1 || ord == 0 || ord == 1,
{
    if a1 < a2 { return -1; }
    if a1 > a2 { return 1; }
    let kc = cmp_key16(k1, k2);
    if kc != 0 { return kc; }
    if e1 < e2 { return -1; }
    if e1 > e2 { return 1; }
    if v1 < v2 { -1 } else if v1 > v2 { 1 } else { 0 }
}

/// Structure-of-Arrays 4KB EAV block (192 entries max, 0 deserialization on read).
#[derive(Clone)]
pub struct EavBlock {
    pub count: u32,
    pub level: u8,
    pub e: [u64; 192],
    pub a: [u32; 192],
    pub op: [u8; 192],
    pub v: [u64; 192],
}

impl EavBlock {
    pub open spec fn wf(&self) -> bool {
        (self.count as usize) <= CAP_EAV
    }

    pub open spec fn sorted(&self) -> bool {
        self.wf()
        && forall |i: int, j: int|
            0 <= i < j < (self.count as int)
            ==> (self.e@[i] < self.e@[j]
                || (self.e@[i] == self.e@[j]
                    && (self.a@[i] < self.a@[j]
                        || (self.a@[i] == self.a@[j] && self.v@[i] <= self.v@[j]))))
    }

    pub fn new(level: u8) -> (b: Self)
        ensures
            b.wf(),
            b.sorted(),
            b.count == 0,
    {
        EavBlock {
            count: 0,
            level,
            e: [0u64; 192],
            a: [0u32; 192],
            op: [0u8; 192],
            v: [0u64; 192],
        }
    }

    /// Binary search lower-bound for (target_e, target_a, target_v).
    /// Returns smallest index idx in 0..=count with entry[idx] >= target.
    pub fn lower_bound(&self, target_e: u64, target_a: u32, target_v: u64) -> (idx: usize)
        requires
            self.wf(),
        ensures
            idx <= self.count as usize,
    {
        let n: usize = self.count as usize;
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo < hi
            invariant
                self.wf(),
                n == self.count as usize,
                lo <= hi && hi <= n,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let ord = cmp_eav_key(self.e[mid], self.a[mid], self.v[mid], target_e, target_a, target_v);
            if ord < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Lower-bound on entity ID only (touches only `self.e` cache lines).
    pub fn lower_bound_e(&self, target_e: u64) -> (idx: usize)
        requires
            self.wf(),
        ensures
            idx <= self.count as usize,
    {
        let n: usize = self.count as usize;
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo < hi
            invariant
                self.wf(),
                n == self.count as usize,
                lo <= hi && hi <= n,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            if self.e[mid] < target_e {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }
}

/// Structure-of-Arrays 4KB AVE block (108 entries max).
#[derive(Clone)]
pub struct AveBlock {
    pub count: u32,
    pub level: u8,
    pub a: [u32; 108],
    pub key16: [CollationKey16; 108],
    pub e: [u64; 108],
    pub v: [u64; 108],
    pub op: [u8; 108],
}

impl AveBlock {
    pub open spec fn wf(&self) -> bool {
        (self.count as usize) <= CAP_AVE
    }

    pub fn new(level: u8) -> (b: Self)
        ensures
            b.wf(),
            b.count == 0,
    {
        AveBlock {
            count: 0,
            level,
            a: [0u32; 108],
            key16: [CollationKey16 { bytes: [0u8; 16] }; 108],
            e: [0u64; 108],
            v: [0u64; 108],
            op: [0u8; 108],
        }
    }

    /// Binary search lower-bound for (target_a, target_key16, target_e).
    pub fn lower_bound_ak(&self, target_a: u32, target_k: &CollationKey16, target_e: u64) -> (idx: usize)
        requires
            self.wf(),
        ensures
            idx <= self.count as usize,
    {
        let n: usize = self.count as usize;
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo < hi
            invariant
                self.wf(),
                n == self.count as usize,
                lo <= hi && hi <= n,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let ord = cmp_ave_key(
                self.a[mid], &self.key16[mid], self.e[mid], 0u64,
                target_a, target_k, target_e, 0u64,
            );
            if ord < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }
}

/// Structure-of-Arrays 4KB VAE block (192 entries max).
#[derive(Clone)]
pub struct VaeBlock {
    pub count: u32,
    pub level: u8,
    pub v_ref: [u64; 192],
    pub a: [u32; 192],
    pub e: [u64; 192],
    pub op: [u8; 192],
}

impl VaeBlock {
    pub open spec fn wf(&self) -> bool {
        (self.count as usize) <= CAP_VAE
    }

    pub fn new(level: u8) -> (b: Self)
        ensures
            b.wf(),
            b.count == 0,
    {
        VaeBlock {
            count: 0,
            level,
            v_ref: [0u64; 192],
            a: [0u32; 192],
            e: [0u64; 192],
            op: [0u8; 192],
        }
    }

    pub fn lower_bound(&self, target_v_ref: u64, target_a: u32, target_e: u64) -> (idx: usize)
        requires
            self.wf(),
        ensures
            idx <= self.count as usize,
    {
        let n: usize = self.count as usize;
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo < hi
            invariant
                self.wf(),
                n == self.count as usize,
                lo <= hi && hi <= n,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let ord = cmp_vae_key(self.v_ref[mid], self.a[mid], self.e[mid], target_v_ref, target_a, target_e);
            if ord < 0 {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }
}

// ============================================================================
// Page Serialization + BLAKE3 Checksum Framing (4096-byte pages)
// ============================================================================

fn write_u32_le(buf: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    buf[off] = (v & 0xFFu32) as u8;
    buf[off + 1] = ((v >> 8u32) & 0xFFu32) as u8;
    buf[off + 2] = ((v >> 16u32) & 0xFFu32) as u8;
    buf[off + 3] = ((v >> 24u32) & 0xFFu32) as u8;
}

fn read_u32_le(buf: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= buf@.len(),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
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

fn read_u64_le(buf: &[u8], off: usize) -> (v: u64)
    requires
        off + 8 <= buf@.len(),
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

pub fn stamp_page_checksum(page: &mut [u8; 4096]) {
    // Bytes 0..32 store metadata, bytes 32..64 store BLAKE3(bytes[0..32] || bytes[64..4096])
    let mut tmp: Vec<u8> = Vec::with_capacity(4064);
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        tmp.push(page[i]);
        i = i + 1;
    }
    let mut j: usize = 64;
    while j < 4096
        invariant 64 <= j <= 4096,
        decreases 4096 - j,
    {
        tmp.push(page[j]);
        j = j + 1;
    }
    let digest = blake3_hash(tmp.as_slice());
    let mut k: usize = 0;
    while k < 32
        invariant 0 <= k <= 32,
        decreases 32 - k,
    {
        page[32 + k] = digest[k];
        k = k + 1;
    }
}

pub fn verify_page_checksum(page: &[u8; 4096]) -> (ok: bool) {
    let mut tmp: Vec<u8> = Vec::with_capacity(4064);
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        tmp.push(page[i]);
        i = i + 1;
    }
    let mut j: usize = 64;
    while j < 4096
        invariant 64 <= j <= 4096,
        decreases 4096 - j,
    {
        tmp.push(page[j]);
        j = j + 1;
    }
    let digest = blake3_hash(tmp.as_slice());
    let mut k: usize = 0;
    while k < 32
        invariant 0 <= k <= 32,
        decreases 32 - k,
    {
        if page[32 + k] != digest[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

pub fn encode_eav_block(blk: &EavBlock) -> (page: [u8; 4096])
    requires
        blk.wf(),
{
    let mut page = [0u8; 4096];
    write_u32_le(&mut page, 0, BLOCK_MAGIC);
    page[4] = BLOCK_KIND_EAV;
    page[5] = blk.level;
    write_u32_le(&mut page, 8, blk.count);
    let n = blk.count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_EAV,
        decreases n - i,
    {
        write_u64_le(&mut page, 64 + i * 8, blk.e[i]);
        write_u32_le(&mut page, 64 + 1536 + i * 4, blk.a[i]);
        page[64 + 1536 + 768 + i] = blk.op[i];
        write_u64_le(&mut page, 64 + 1536 + 768 + 192 + i * 8, blk.v[i]);
        i = i + 1;
    }
    stamp_page_checksum(&mut page);
    page
}

pub fn decode_eav_block(page: &[u8; 4096]) -> (res: Option<EavBlock>)
    ensures
        match res {
            Some(b) => b.wf(),
            None => true,
        },
{
    if !verify_page_checksum(page) {
        return None;
    }
    if read_u32_le(page, 0) != BLOCK_MAGIC || page[4] != BLOCK_KIND_EAV {
        return None;
    }
    let count = read_u32_le(page, 8);
    if (count as usize) > CAP_EAV {
        return None;
    }
    let mut blk = EavBlock::new(page[5]);
    blk.count = count;
    let n = count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_EAV,
        decreases n - i,
    {
        blk.e[i] = read_u64_le(page, 64 + i * 8);
        blk.a[i] = read_u32_le(page, 64 + 1536 + i * 4);
        blk.op[i] = page[64 + 1536 + 768 + i];
        blk.v[i] = read_u64_le(page, 64 + 1536 + 768 + 192 + i * 8);
        i = i + 1;
    }
    Some(blk)
}

pub fn encode_ave_block(blk: &AveBlock) -> (page: [u8; 4096])
    requires
        blk.wf(),
{
    let mut page = [0u8; 4096];
    write_u32_le(&mut page, 0, BLOCK_MAGIC);
    page[4] = BLOCK_KIND_AVE;
    page[5] = blk.level;
    write_u32_le(&mut page, 8, blk.count);
    let n = blk.count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_AVE,
        decreases n - i,
    {
        write_u32_le(&mut page, 64 + i * 4, blk.a[i]);
        let mut b: usize = 0;
        while b < 16
            invariant
                0 <= b <= 16,
                i < CAP_AVE,
            decreases 16 - b,
        {
            page[64 + 432 + i * 16 + b] = blk.key16[i].bytes[b];
            b = b + 1;
        }
        write_u64_le(&mut page, 64 + 432 + 1728 + i * 8, blk.e[i]);
        write_u64_le(&mut page, 64 + 432 + 1728 + 864 + i * 8, blk.v[i]);
        page[64 + 432 + 1728 + 864 + 864 + i] = blk.op[i];
        i = i + 1;
    }
    stamp_page_checksum(&mut page);
    page
}

pub fn decode_ave_block(page: &[u8; 4096]) -> (res: Option<AveBlock>)
    ensures
        match res {
            Some(b) => b.wf(),
            None => true,
        },
{
    if !verify_page_checksum(page) {
        return None;
    }
    if read_u32_le(page, 0) != BLOCK_MAGIC || page[4] != BLOCK_KIND_AVE {
        return None;
    }
    let count = read_u32_le(page, 8);
    if (count as usize) > CAP_AVE {
        return None;
    }
    let mut blk = AveBlock::new(page[5]);
    blk.count = count;
    let n = count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_AVE,
        decreases n - i,
    {
        blk.a[i] = read_u32_le(page, 64 + i * 4);
        let mut kb = [0u8; 16];
        let mut b: usize = 0;
        while b < 16
            invariant
                0 <= b <= 16,
                i < CAP_AVE,
            decreases 16 - b,
        {
            kb[b] = page[64 + 432 + i * 16 + b];
            b = b + 1;
        }
        blk.key16[i] = CollationKey16 { bytes: kb };
        blk.e[i] = read_u64_le(page, 64 + 432 + 1728 + i * 8);
        blk.v[i] = read_u64_le(page, 64 + 432 + 1728 + 864 + i * 8);
        blk.op[i] = page[64 + 432 + 1728 + 864 + 864 + i];
        i = i + 1;
    }
    Some(blk)
}

pub fn encode_vae_block(blk: &VaeBlock) -> (page: [u8; 4096])
    requires
        blk.wf(),
{
    let mut page = [0u8; 4096];
    write_u32_le(&mut page, 0, BLOCK_MAGIC);
    page[4] = BLOCK_KIND_VAE;
    page[5] = blk.level;
    write_u32_le(&mut page, 8, blk.count);
    let n = blk.count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_VAE,
        decreases n - i,
    {
        write_u64_le(&mut page, 64 + i * 8, blk.v_ref[i]);
        write_u32_le(&mut page, 64 + 1536 + i * 4, blk.a[i]);
        write_u64_le(&mut page, 64 + 1536 + 768 + i * 8, blk.e[i]);
        page[64 + 1536 + 768 + 1536 + i] = blk.op[i];
        i = i + 1;
    }
    stamp_page_checksum(&mut page);
    page
}

pub fn decode_vae_block(page: &[u8; 4096]) -> (res: Option<VaeBlock>)
    ensures
        match res {
            Some(b) => b.wf(),
            None => true,
        },
{
    if !verify_page_checksum(page) {
        return None;
    }
    if read_u32_le(page, 0) != BLOCK_MAGIC || page[4] != BLOCK_KIND_VAE {
        return None;
    }
    let count = read_u32_le(page, 8);
    if (count as usize) > CAP_VAE {
        return None;
    }
    let mut blk = VaeBlock::new(page[5]);
    blk.count = count;
    let n = count as usize;
    let mut i: usize = 0;
    while i < n
        invariant
            blk.wf(),
            n == blk.count as usize,
            0 <= i <= n && n <= CAP_VAE,
        decreases n - i,
    {
        blk.v_ref[i] = read_u64_le(page, 64 + i * 8);
        blk.a[i] = read_u32_le(page, 64 + 1536 + i * 4);
        blk.e[i] = read_u64_le(page, 64 + 1536 + 768 + i * 8);
        blk.op[i] = page[64 + 1536 + 768 + 1536 + i];
        i = i + 1;
    }
    Some(blk)
}

} // verus!
