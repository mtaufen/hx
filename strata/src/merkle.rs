use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::hash::*;
use crate::node::*;
use crate::shape::*;
use crate::hamt::*;
use crate::vec_trie::*;

verus! {

// ============================================================================
// Incremental Canonical BLAKE3 Merkle Hashing
// ============================================================================
//
// Domain separation tags (ensuring type confusion across digests is impossible):
//   0x01: Nil
//   0x02: Bool
//   0x03: Int (canonical signed 64/bigint bytes)
//   0x04: U64
//   0x05: F64 (canonical NaN-normalized IEEE-754 LE)
//   0x06: Dec128
//   0x07: Str (UTF-8 bytes; identical for InlineStr, Str, and Str SliceView!)
//   0x08: Bin (raw bytes; identical for InlineBin, Bin, and Bin SliceView!)
//   0x09: Vec (or Vec SliceView — hashes logical element sequence!)
//   0x0A: Map (canonical structural HAMT node or EmptyMap)
//   0x0B: Set (canonical sorted element digests)
//   0x0C: Variant (tag_name || payload_digest)
//   0x0D: OrderedMap (sequence of (key_digest, val_digest) preserving order)
//   0x0E: Record (canonical sorted (field_name_digest, val_digest) pairs)

pub const DOM_NIL: u8 = 0x01;
pub const DOM_BOOL: u8 = 0x02;
pub const DOM_INT: u8 = 0x03;
pub const DOM_U64: u8 = 0x04;
pub const DOM_F64: u8 = 0x05;
pub const DOM_DEC128: u8 = 0x06;
pub const DOM_STR: u8 = 0x07;
pub const DOM_BIN: u8 = 0x08;
pub const DOM_VEC: u8 = 0x09;
pub const DOM_MAP: u8 = 0x0A;
pub const DOM_SET: u8 = 0x0B;
pub const DOM_VARIANT: u8 = 0x0C;
pub const DOM_ORDERED_MAP: u8 = 0x0D;
pub const DOM_RECORD: u8 = 0x0E;

pub const MAX_MERKLE_DEPTH: usize = 64;

/// O(1) open-addressed power-of-2 hash table caching Merkle digests by frozen `node_addr`
/// (`< freeze_watermark`). Any immutable node below `freeze_watermark` never changes, so its
/// cached Digest32 remains valid forever across CoW snapshots!
#[derive(Clone)]
pub struct MerkleCache {
    pub keys: Vec<usize>,
    pub vals: Vec<Digest32>,
    pub count: usize,
}

#[inline]
fn merkle_hash_addr(addr: usize, mask: usize) -> (idx: usize)
    requires mask > 0,
    ensures idx <= mask,
{
    let h = (addr as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15u64);
    let mixed = h ^ (h >> 29u64);
    #[cfg_attr(verus_keep_ghost, verifier::truncate)]
    let m_usize = mixed as usize;
    let res = m_usize & mask;
    assert(res <= mask) by (bit_vector)
        requires res == (m_usize & mask);
    res
}

impl MerkleCache {
    pub closed spec fn wf(&self) -> bool {
        self.keys@.len() == self.vals@.len()
        && self.keys@.len() >= 16
        && self.count < self.keys@.len()
    }

    pub fn new() -> (c: Self)
        ensures c.wf(),
    {
        let cap: usize = 16;
        let mut keys: Vec<usize> = Vec::with_capacity(cap);
        let mut vals: Vec<Digest32> = Vec::with_capacity(cap);
        let mut i: usize = 0;
        while i < cap
            invariant
                i <= cap && cap == 16,
                keys@.len() == i,
                vals@.len() == i,
            decreases cap - i,
        {
            keys.push(usize::MAX);
            vals.push([0u8; 32]);
            i = i + 1;
        }
        MerkleCache { keys, vals, count: 0 }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn clear(&mut self)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let cap = self.keys.len();
        let mut i: usize = 0;
        while i < cap
            invariant
                i <= cap,
                cap == self.keys@.len(),
                self.keys@.len() == self.vals@.len(),
                cap >= 16,
            decreases cap - i,
        {
            self.keys.set(i, usize::MAX);
            i = i + 1;
        }
        self.count = 0;
    }

    pub fn get(&self, addr: usize) -> Option<Digest32>
        requires self.wf(),
    {
        if addr == usize::MAX {
            return None;
        }
        let cap = self.keys.len();
        let mask = cap - 1;
        let mut slot = merkle_hash_addr(addr, mask);
        if slot >= cap {
            slot = slot % cap;
        }
        let mut steps: usize = 0;
        while steps < cap
            invariant
                self.wf(),
                cap == self.keys@.len(),
                slot < cap,
                steps <= cap,
            decreases cap - steps,
        {
            let k = self.keys[slot];
            if k == addr {
                return Some(self.vals[slot]);
            }
            if k == usize::MAX {
                return None;
            }
            slot = if slot + 1 < cap { slot + 1 } else { 0 };
            steps = steps + 1;
        }
        None
    }

    fn rehash(&mut self, new_cap: usize)
        requires
            old(self).wf(),
            new_cap >= old(self).keys@.len(),
            new_cap > old(self).count,
            new_cap <= usize::MAX / 2,
        ensures
            final(self).wf(),
            final(self).keys@.len() == new_cap,
    {
        let old_cap = self.keys.len();
        let mut new_keys: Vec<usize> = Vec::with_capacity(new_cap);
        let mut new_vals: Vec<Digest32> = Vec::with_capacity(new_cap);
        let mut z: usize = 0;
        while z < new_cap
            invariant
                z <= new_cap,
                new_keys@.len() == z,
                new_vals@.len() == z,
            decreases new_cap - z,
        {
            new_keys.push(usize::MAX);
            new_vals.push([0u8; 32]);
            z = z + 1;
        }
        let mask = new_cap - 1;
        let mut new_count: usize = 0;
        let mut i: usize = 0;
        while i < old_cap
            invariant
                self.wf(),
                old_cap == self.keys@.len(),
                new_keys@.len() == new_cap,
                new_vals@.len() == new_cap,
                new_cap >= 16 && mask == new_cap - 1,
                new_count < new_cap,
                i <= old_cap,
            decreases old_cap - i,
        {
            let k = self.keys[i];
            if k != usize::MAX {
                let v = self.vals[i];
                let mut slot = merkle_hash_addr(k, mask);
                if slot >= new_cap {
                    slot = slot % new_cap;
                }
                let mut steps: usize = 0;
                while steps < new_cap
                    invariant
                        new_keys@.len() == new_cap,
                        new_vals@.len() == new_cap,
                        new_count < new_cap,
                        slot < new_cap,
                        steps <= new_cap,
                    decreases new_cap - steps,
                {
                    if new_keys[slot] == usize::MAX || new_keys[slot] == k {
                        if new_keys[slot] == usize::MAX && new_count < new_cap - 1 {
                            new_keys.set(slot, k);
                            new_vals.set(slot, v);
                            new_count = new_count + 1;
                        } else if new_keys[slot] == k {
                            new_vals.set(slot, v);
                        }
                        break;
                    }
                    slot = if slot + 1 < new_cap { slot + 1 } else { 0 };
                    steps = steps + 1;
                }
            }
            i = i + 1;
        }
        self.keys = new_keys;
        self.vals = new_vals;
        self.count = new_count;
    }

    pub fn insert(&mut self, addr: usize, digest: Digest32)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if addr == usize::MAX {
            return;
        }
        let cap = self.keys.len();
        if self.count >= cap / 2 {
            if cap > usize::MAX / 4 {
                return;
            }
            self.rehash(cap * 2);
        }
        let cur_cap = self.keys.len();
        let mask = cur_cap - 1;
        let mut slot = merkle_hash_addr(addr, mask);
        if slot >= cur_cap {
            slot = slot % cur_cap;
        }
        let mut steps: usize = 0;
        while steps < cur_cap
            invariant
                self.wf(),
                cur_cap == self.keys@.len(),
                slot < cur_cap,
                steps <= cur_cap,
            decreases cur_cap - steps,
        {
            let k = self.keys[slot];
            if k == addr {
                self.vals.set(slot, digest);
                return;
            }
            if k == usize::MAX {
                if self.count < cur_cap - 1 {
                    self.keys.set(slot, addr);
                    self.vals.set(slot, digest);
                    self.count = self.count + 1;
                }
                return;
            }
            slot = if slot + 1 < cur_cap { slot + 1 } else { 0 };
            steps = steps + 1;
        }
    }
}

fn digest_cmp(a: &Digest32, b: &Digest32) -> i8 {
    let mut i: usize = 0;
    while i < 32
        invariant i <= 32,
        decreases 32 - i,
    {
        if a[i] < b[i] { return -1i8; }
        if a[i] > b[i] { return 1i8; }
        i = i + 1;
    }
    0i8
}

/// O(N log N) bottom-up iterative mergesort of `(Digest32, Digest32)` pairs by key digest.
fn sort_kv_digests(pairs: &mut Vec<(Digest32, Digest32)>) {
    let n = pairs.len();
    if n <= 1 {
        return;
    }
    let mut scratch: Vec<(Digest32, Digest32)> = Vec::with_capacity(n);
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n && n == pairs@.len(),
            scratch@.len() == z,
        decreases n - z,
    {
        scratch.push(pairs[z]);
        z = z + 1;
    }
    let mut width: usize = 1;
    while width < n
        invariant
            n == pairs@.len() && n == scratch@.len(),
            width >= 1,
        decreases if n > width { n - width } else { 0 },
    {
        let mut left: usize = 0;
        while left < n
            invariant
                n == pairs@.len() && n == scratch@.len(),
                width >= 1 && width < n,
                left <= n,
            decreases n - left,
        {
            let mid = if width <= n - left { left + width } else { n };
            let right = if width <= n - mid { mid + width } else { n };
            let mut l = left;
            let mut r = mid;
            let mut k = left;
            while k < right
                invariant
                    n == pairs@.len() && n == scratch@.len(),
                    left <= l && l <= mid && mid <= r && r <= right && right <= n,
                    left <= k && k <= right,
                    (l - left) + (r - mid) == k - left,
                decreases right - k,
            {
                let take_left = if l < mid {
                    if r < right {
                        digest_cmp(&pairs[l].0, &pairs[r].0) <= 0i8
                    } else {
                        true
                    }
                } else {
                    false
                };
                if take_left {
                    scratch.set(k, pairs[l]);
                    l = l + 1;
                } else {
                    scratch.set(k, pairs[r]);
                    r = r + 1;
                }
                k = k + 1;
            }
            let mut c = left;
            while c < right
                invariant
                    n == pairs@.len() && n == scratch@.len(),
                    left <= c && c <= right && right <= n,
                decreases right - c,
            {
                pairs.set(c, scratch[c]);
                c = c + 1;
            }
            left = right;
        }
        if width > n / 2 {
            break;
        }
        width = width * 2;
    }
}

/// O(N log N) bottom-up iterative mergesort of `Digest32` elements (for Set hashing).
fn sort_digests(items: &mut Vec<Digest32>) {
    let n = items.len();
    if n <= 1 {
        return;
    }
    let mut scratch: Vec<Digest32> = Vec::with_capacity(n);
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n && n == items@.len(),
            scratch@.len() == z,
        decreases n - z,
    {
        scratch.push(items[z]);
        z = z + 1;
    }
    let mut width: usize = 1;
    while width < n
        invariant
            n == items@.len() && n == scratch@.len(),
            width >= 1,
        decreases if n > width { n - width } else { 0 },
    {
        let mut left: usize = 0;
        while left < n
            invariant
                n == items@.len() && n == scratch@.len(),
                width >= 1 && width < n,
                left <= n,
            decreases n - left,
        {
            let mid = if width <= n - left { left + width } else { n };
            let right = if width <= n - mid { mid + width } else { n };
            let mut l = left;
            let mut r = mid;
            let mut k = left;
            while k < right
                invariant
                    n == items@.len() && n == scratch@.len(),
                    left <= l && l <= mid && mid <= r && r <= right && right <= n,
                    left <= k && k <= right,
                    (l - left) + (r - mid) == k - left,
                decreases right - k,
            {
                let take_left = if l < mid {
                    if r < right {
                        digest_cmp(&items[l], &items[r]) <= 0i8
                    } else {
                        true
                    }
                } else {
                    false
                };
                if take_left {
                    scratch.set(k, items[l]);
                    l = l + 1;
                } else {
                    scratch.set(k, items[r]);
                    r = r + 1;
                }
                k = k + 1;
            }
            let mut c = left;
            while c < right
                invariant
                    n == items@.len() && n == scratch@.len(),
                    left <= c && c <= right && right <= n,
                decreases right - c,
            {
                items.set(c, scratch[c]);
                c = c + 1;
            }
            left = right;
        }
        if width > n / 2 {
            break;
        }
        width = width * 2;
    }
}

/// Stream `byte_len` bytes starting at `byte_offset` inside packed arena words (`words_start..`)
/// directly into `FastBlake3Hasher` using a 64-byte stack buffer (zero heap allocations).
fn stream_arena_bytes(
    h: &mut FastBlake3Hasher,
    arena: &Arena,
    words_start: usize,
    byte_offset: usize,
    byte_len: usize,
)
    requires
        arena.wf(),
        byte_offset <= usize::MAX - byte_len,
        words_start + spec_words_for_bytes((byte_offset + byte_len) as nat) <= arena.words@.len(),
{
    let arena_len = arena.len();
    let mut buf: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < byte_len
        invariant
            arena.wf(),
            arena_len == arena.words@.len(),
            i <= byte_len,
            byte_offset <= usize::MAX - byte_len,
            words_start + spec_words_for_bytes((byte_offset + byte_len) as nat) <= arena_len,
        decreases byte_len - i,
    {
        let rem = byte_len - i;
        let chunk = if rem > 64 { 64 } else { rem };
        let mut k: usize = 0;
        while k < chunk
            invariant
                arena.wf(),
                arena_len == arena.words@.len(),
                k <= chunk && chunk <= 64,
                i + chunk <= byte_len,
                byte_offset <= usize::MAX - byte_len,
                words_start + spec_words_for_bytes((byte_offset + byte_len) as nat) <= arena_len,
            decreases chunk - k,
        {
            let pos = byte_offset + i + k;
            let woff = pos / 8usize;
            assert(woff < spec_words_for_bytes((byte_offset + byte_len) as nat)) by (nonlinear_arith)
                requires
                    pos < byte_offset + byte_len,
                    woff == pos / 8usize;
            let widx = words_start + woff;
            let word = arena.read_word(widx);
            let shift = ((pos % 8usize) * 8usize) as u64;
            let byte_u64 = (word >> shift) & 0xFFu64;
            assert(byte_u64 <= 0xFFu64) by (bit_vector)
                requires byte_u64 == (word >> shift) & 0xFFu64;
            let b = byte_u64 as u8;
            buf[k] = b;
            k = k + 1;
        }
        if chunk == 64 {
            h.update(&buf);
        } else {
            let mut m: usize = 0;
            while m < chunk
                invariant m <= chunk && chunk < 64,
                decreases chunk - m,
            {
                h.update_u8(buf[m]);
                m = m + 1;
            }
        }
        i = i + chunk;
    }
}

/// Range-aware O(hi - lo) DFS streaming Merkle hasher for `KIND_VEC` & `KIND_SLICE_VIEW(VEC)`.
fn merkle_hash_vec_range(
    arena: &Arena,
    syms: &SymbolTable,
    node_addr: usize,
    expected_depth: u8,
    lo: u64,
    hi: u64,
    cache: &mut MerkleCache,
    hasher: &mut FastBlake3Hasher,
    depth: usize,
) -> (res: Option<()>)
    requires
        arena.wf(),
        syms.wf(),
        old(cache).wf(),
        lo <= hi,
        expected_depth <= VEC_MAX_DEPTH,
        depth <= MAX_MERKLE_DEPTH,
    ensures
        final(cache).wf(),
    decreases (MAX_MERKLE_DEPTH - depth) as int, expected_depth as int,
{
    if depth >= MAX_MERKLE_DEPTH {
        return None;
    }
    if lo == hi {
        return Some(());
    }
    let (d, total_len, num_slots) = vec_read_meta(arena, node_addr)?;
    if d != expected_depth || hi > total_len {
        return None;
    }
    let arena_len = arena.len();
    if d == 0 {
        let lo_u = lo as usize;
        let hi_u = hi as usize;
        let mut idx = lo_u;
        while idx < hi_u
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                arena_len == arena.words@.len(),
                node_addr + 1 + num_slots <= arena_len,
                hi_u <= num_slots,
                idx <= hi_u,
                depth < MAX_MERKLE_DEPTH,
            decreases hi_u - idx,
        {
            let slot = node_addr + 1 + idx;
            let v = Val64 { raw: arena.read_word(slot) };
            let dg = merkle_hash_val(arena, syms, slot, v, cache, depth + 1)?;
            hasher.update(&dg);
            idx = idx + 1;
        }
        return Some(());
    }

    let stride = pow16(d);
    let mut c: usize = 0;
    while c < num_slots
        invariant
            arena.wf(),
            syms.wf(),
            cache.wf(),
            arena_len == arena.words@.len(),
            node_addr + 1 + num_slots <= arena_len,
            c <= num_slots && num_slots <= 16,
            d == expected_depth && d > 0 && d <= VEC_MAX_DEPTH,
            stride == spec_pow16(d),
            lo <= hi && hi <= total_len,
            total_len <= (num_slots as u64) * stride,
            depth < MAX_MERKLE_DEPTH,
        decreases num_slots - c,
    {
        let c_u64 = c as u64;
        let c_lo = c_u64 * stride;
        let c_hi_raw = (c_u64 + 1u64) * stride;
        let c_hi = if c_hi_raw < total_len { c_hi_raw } else { total_len };
        if c_hi > lo && c_lo < hi {
            let sub_lo = if lo > c_lo { lo - c_lo } else { 0u64 };
            let sub_hi = if hi < c_hi { hi - c_lo } else { c_hi - c_lo };
            let child_slot = node_addr + 1 + c;
            let child_ref = Val64 { raw: arena.read_word(child_slot) };
            let (ckind, crel) = match val_tag(child_ref) {
                ValTag::Ref44 => decode_ref44(child_ref),
                _ => return None,
            };
            if ckind != KIND_VEC {
                return None;
            }
            let child_addr = resolve_rel_addr(child_slot, crel, arena_len, false)?;
            merkle_hash_vec_range(arena, syms, child_addr, d - 1, sub_lo, sub_hi, cache, hasher, depth)?;
        }
        c = c + 1;
    }
    Some(())
}

/// Compute the canonical BLAKE3 Merkle digest of any `Val64` stored at `slot_base` in `arena`.
/// Uses `cache` to skip re-hashing unchanged frozen subtrees (`addr < arena.freeze_watermark`).
pub fn merkle_hash_val(
    arena: &Arena,
    syms: &SymbolTable,
    slot_base: usize,
    val: Val64,
    cache: &mut MerkleCache,
    depth: usize,
) -> (res: Option<Digest32>)
    requires
        arena.wf(),
        syms.wf(),
        old(cache).wf(),
        depth <= MAX_MERKLE_DEPTH,
    ensures
        final(cache).wf(),
    decreases (MAX_MERKLE_DEPTH - depth) as int, (VEC_MAX_DEPTH + 2) as int,
{
    if depth >= MAX_MERKLE_DEPTH {
        return None;
    }
    match val_tag(val) {
        ValTag::Nil => Some(fast_blake3_domain_hash(DOM_NIL, &[])),
        ValTag::Bool => {
            let b: u8 = if val_decode_bool(val) { 1u8 } else { 0u8 };
            Some(fast_blake3_domain_hash(DOM_BOOL, &[b]))
        },
        ValTag::F64 => Some(fast_blake3_domain_hash_u64(DOM_F64, val.raw)),
        ValTag::I48 => {
            let v = decode_i48(val);
            #[cfg_attr(verus_keep_ghost, verifier::truncate)]
            let vu = v as u64;
            Some(fast_blake3_domain_hash_u64(DOM_INT, vu))
        },
        ValTag::InlineStr => {
            let mut tmp = [0u8; 6];
            let len = decode_inline_bytes(val, &mut tmp);
            Some(fast_blake3_domain_hash_inline6(DOM_STR, &tmp, len))
        },
        ValTag::InlineBin => {
            let mut tmp = [0u8; 6];
            let len = decode_inline_bytes(val, &mut tmp);
            Some(fast_blake3_domain_hash_inline6(DOM_BIN, &tmp, len))
        },
        ValTag::EmptyVec => Some(fast_blake3_domain_hash_u64(DOM_VEC, 0u64)),
        ValTag::EmptyMap => Some(fast_blake3_domain_hash_u64(DOM_MAP, 0u64)),
        ValTag::Tombstone | ValTag::Invalid => None,
        ValTag::Ref44 => {
            let arena_len = arena.len();
            if slot_base >= arena_len {
                return None;
            }
            let (kind, rel) = decode_ref44(val);
            let addr = resolve_rel_addr(slot_base, rel, arena_len, false)?;
            if addr < arena.freeze_watermark {
                if let Some(cached) = cache.get(addr) {
                    return Some(cached);
                }
            }
            let hdr = arena.read_word(addr);
            if header_kind(hdr) != kind {
                return None;
            }
            let digest = merkle_hash_node(arena, syms, addr, kind, cache, depth + 1)?;
            if addr < arena.freeze_watermark {
                cache.insert(addr, digest);
            }
            Some(digest)
        },
    }
}

fn merkle_hash_node(
    arena: &Arena,
    syms: &SymbolTable,
    addr: usize,
    kind: u8,
    cache: &mut MerkleCache,
    depth: usize,
) -> (res: Option<Digest32>)
    requires
        arena.wf(),
        syms.wf(),
        old(cache).wf(),
        addr < arena.words@.len(),
        depth <= MAX_MERKLE_DEPTH,
    ensures
        final(cache).wf(),
    decreases (MAX_MERKLE_DEPTH - depth) as int, (VEC_MAX_DEPTH + 1) as int,
{
    if depth >= MAX_MERKLE_DEPTH {
        return None;
    }
    let arena_len = arena.len();
    let hdr = arena.read_word(addr);

    if kind == KIND_I64 {
        if arena_len - addr < 2 { return None; }
        let v = arena.read_word(addr + 1);
        Some(fast_blake3_domain_hash_u64(DOM_INT, v))
    } else if kind == KIND_U64 {
        if arena_len - addr < 2 { return None; }
        let v = arena.read_word(addr + 1);
        Some(fast_blake3_domain_hash_u64(DOM_U64, v))
    } else if kind == KIND_DEC128 {
        if arena_len - addr < 3 { return None; }
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_DEC128);
        h.update_u8(header_flags(hdr));
        h.update_u64_le(arena.read_word(addr + 1));
        h.update_u64_le(arena.read_word(addr + 2));
        Some(h.finalize())
    } else if kind == KIND_BIGINT {
        let sign = header_flags(hdr);
        let limbs_u64 = header_len(hdr);
        if limbs_u64 > (usize::MAX - 2) as u64 { return None; }
        let limbs = limbs_u64 as usize;
        if arena_len - addr < 1 + limbs { return None; }
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_INT);
        h.update_u8(sign);
        let mut i: usize = 0;
        while i < limbs
            invariant
                arena.wf(),
                cache.wf(),
                arena_len == arena.words@.len(),
                i <= limbs,
                addr + 1 + limbs <= arena_len,
            decreases limbs - i,
        {
            h.update_u64_le(arena.read_word(addr + 1 + i));
            i = i + 1;
        }
        Some(h.finalize())
    } else if kind == KIND_STR || kind == KIND_BIN {
        let blen_u64 = header_len(hdr);
        if blen_u64 > (usize::MAX - 8) as u64 { return None; }
        let blen = blen_u64 as usize;
        let wcount = words_for_bytes(blen);
        if arena_len - addr < 1 + wcount { return None; }
        let dom = if kind == KIND_STR { DOM_STR } else { DOM_BIN };
        let mut h = FastBlake3Hasher::new();
        h.update_u8(dom);
        stream_arena_bytes(&mut h, arena, addr + 1, 0, blen);
        Some(h.finalize())
    } else if kind == KIND_VEC {
        let (vdepth, total_len, _) = vec_read_meta(arena, addr)?;
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_VEC);
        h.update_u64_le(total_len);
        merkle_hash_vec_range(arena, syms, addr, vdepth, 0u64, total_len, cache, &mut h, depth)?;
        Some(h.finalize())
    } else if kind == KIND_SLICE_VIEW {
        let (subkind, backing_addr, start, slice_len) = slice_view_read_meta(arena, addr)?;
        if subkind == KIND_VEC {
            if slice_len == 0 {
                return Some(fast_blake3_domain_hash_u64(DOM_VEC, 0u64));
            }
            let (vdepth, _, _) = vec_read_meta(arena, backing_addr)?;
            if start > u64::MAX - slice_len { return None; }
            let mut h = FastBlake3Hasher::new();
            h.update_u8(DOM_VEC);
            h.update_u64_le(slice_len);
            merkle_hash_vec_range(arena, syms, backing_addr, vdepth, start, start + slice_len, cache, &mut h, depth)?;
            Some(h.finalize())
        } else {
            let bhdr = arena.read_word(backing_addr);
            if header_kind(bhdr) != subkind { return None; }
            let blen_u64 = header_len(bhdr);
            if blen_u64 > (usize::MAX - 8) as u64 { return None; }
            if start > blen_u64 || slice_len > blen_u64 - start { return None; }
            let blen = blen_u64 as usize;
            let wcount = words_for_bytes(blen);
            if arena_len - backing_addr < 1 + wcount { return None; }
            let s = start as usize;
            let l = slice_len as usize;
            let dom = if subkind == KIND_STR { DOM_STR } else { DOM_BIN };
            let mut h = FastBlake3Hasher::new();
            h.update_u8(dom);
            stream_arena_bytes(&mut h, arena, backing_addr + 1, s, l);
            Some(h.finalize())
        }
    } else if kind == KIND_MAP {
        // Canonical structural HAMT Merkle hashing (`DOM_MAP`):
        // Every unchanged frozen HAMT child branch hits `MerkleCache` in O(1),
        // giving O(changed_path) Merkle hashing on CoW map edits while remaining
        // 100% canonical across insertion/deletion order!
        let (shift, lmask, bmask, lcnt, bcnt) = hamt_read_node_meta(arena, addr)?;
        if shift == 32u8 {
            let mut pairs: Vec<(Digest32, Digest32)> = Vec::with_capacity(lcnt);
            let mut i: usize = 0;
            while i < lcnt
                invariant
                    arena.wf(),
                    syms.wf(),
                    cache.wf(),
                    arena_len == arena.words@.len(),
                    addr + 2 + 2 * lcnt <= arena_len,
                    depth < MAX_MERKLE_DEPTH,
                    i <= lcnt,
                decreases lcnt - i,
            {
                let ks = addr + 2 + 2 * i;
                let vs = ks + 1;
                let kd = merkle_hash_val(arena, syms, ks, Val64 { raw: arena.read_word(ks) }, cache, depth + 1)?;
                let vd = merkle_hash_val(arena, syms, vs, Val64 { raw: arena.read_word(vs) }, cache, depth + 1)?;
                pairs.push((kd, vd));
                i = i + 1;
            }
            sort_kv_digests(&mut pairs);
            let mut h = FastBlake3Hasher::new();
            h.update_u8(DOM_MAP);
            h.update_u8(32u8);
            h.update_u16_le(lcnt as u16);
            let mut j: usize = 0;
            while j < pairs.len()
                invariant cache.wf(), j <= pairs@.len(),
                decreases pairs@.len() - j,
            {
                h.update(&pairs[j].0);
                h.update(&pairs[j].1);
                j = j + 1;
            }
            return Some(h.finalize());
        }
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_MAP);
        h.update_u8(shift);
        h.update_u16_le(lmask);
        h.update_u16_le(bmask);
        let mut i: usize = 0;
        while i < lcnt
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                arena_len == arena.words@.len(),
                addr + 2 + 2 * lcnt + bcnt <= arena_len,
                depth < MAX_MERKLE_DEPTH,
                i <= lcnt,
            decreases lcnt - i,
        {
            let ks = addr + 2 + 2 * i;
            let vs = ks + 1;
            let kd = merkle_hash_val(arena, syms, ks, Val64 { raw: arena.read_word(ks) }, cache, depth + 1)?;
            let vd = merkle_hash_val(arena, syms, vs, Val64 { raw: arena.read_word(vs) }, cache, depth + 1)?;
            h.update(&kd);
            h.update(&vd);
            i = i + 1;
        }
        let mut b: usize = 0;
        while b < bcnt
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                arena_len == arena.words@.len(),
                addr + 2 + 2 * lcnt + bcnt <= arena_len,
                depth < MAX_MERKLE_DEPTH,
                b <= bcnt,
            decreases bcnt - b,
        {
            let cs = addr + 2 + 2 * lcnt + b;
            let cv = Val64 { raw: arena.read_word(cs) };
            let cd = merkle_hash_val(arena, syms, cs, cv, cache, depth + 1)?;
            h.update(&cd);
            b = b + 1;
        }
        Some(h.finalize())
    } else if kind == KIND_RECORD {
        let fcnt_u64 = header_len(hdr);
        if fcnt_u64 > (usize::MAX - 2) as u64 { return None; }
        let fcnt = fcnt_u64 as usize;
        if arena_len - addr < 2 + fcnt { return None; }
        let sref = Val64 { raw: arena.read_word(addr + 1) };
        let (skind, srel) = match val_tag(sref) {
            ValTag::Ref44 => decode_ref44(sref),
            _ => return None,
        };
        if skind != KIND_SHAPE { return None; }
        let saddr = resolve_rel_addr(addr + 1, srel, arena_len, false)?;
        let shdr = arena.read_word(saddr);
        if header_kind(shdr) != KIND_SHAPE || header_len(shdr) != fcnt_u64 { return None; }
        if arena_len - saddr < 2 + fcnt { return None; }

        let mut pairs: Vec<(Digest32, Digest32)> = Vec::with_capacity(fcnt);
        let mut i: usize = 0;
        while i < fcnt
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                depth < MAX_MERKLE_DEPTH,
                arena_len == arena.words@.len(),
                saddr + 2 + fcnt <= arena_len,
                addr + 2 + fcnt <= arena_len,
                i <= fcnt,
            decreases fcnt - i,
        {
            let sid_u64 = arena.read_word(saddr + 2 + i);
            if sid_u64 > 0xFFFF_FFFFu64 { return None; }
            let name = match syms.get_name(sid_u64 as u32) {
                Some(n) => n,
                None => return None,
            };
            if name.len() >= usize::MAX { return None; }
            let kd = fast_blake3_domain_hash(DOM_STR, name);
            let vslot = addr + 2 + i;
            let vv = Val64 { raw: arena.read_word(vslot) };
            let vd = merkle_hash_val(arena, syms, vslot, vv, cache, depth + 1)?;
            pairs.push((kd, vd));
            i = i + 1;
        }
        sort_kv_digests(&mut pairs);
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_RECORD);
        h.update_u64_le(pairs.len() as u64);
        let mut j: usize = 0;
        while j < pairs.len()
            invariant cache.wf(), j <= pairs@.len(),
            decreases pairs@.len() - j,
        {
            h.update(&pairs[j].0);
            h.update(&pairs[j].1);
            j = j + 1;
        }
        Some(h.finalize())
    } else if kind == KIND_SET {
        let cnt_u64 = header_len(hdr);
        if cnt_u64 > (usize::MAX - 2) as u64 { return None; }
        let cnt = cnt_u64 as usize;
        if arena_len - addr < 1 + cnt { return None; }
        let mut items: Vec<Digest32> = Vec::with_capacity(cnt);
        let mut i: usize = 0;
        while i < cnt
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                depth < MAX_MERKLE_DEPTH,
                arena_len == arena.words@.len(),
                addr + 1 + cnt <= arena_len,
                i <= cnt,
            decreases cnt - i,
        {
            let eslot = addr + 1 + i;
            let ev = Val64 { raw: arena.read_word(eslot) };
            let ed = merkle_hash_val(arena, syms, eslot, ev, cache, depth + 1)?;
            items.push(ed);
            i = i + 1;
        }
        sort_digests(&mut items);
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_SET);
        h.update_u64_le(items.len() as u64);
        let mut j: usize = 0;
        while j < items.len()
            invariant cache.wf(), j <= items@.len(),
            decreases items@.len() - j,
        {
            h.update(&items[j]);
            j = j + 1;
        }
        Some(h.finalize())
    } else if kind == KIND_VARIANT {
        if arena_len - addr < 2 { return None; }
        let sid_u64 = header_len(hdr);
        if sid_u64 > 0xFFFF_FFFFu64 { return None; }
        let tag_name = match syms.get_name(sid_u64 as u32) {
            Some(n) => n,
            None => return None,
        };
        if tag_name.len() >= usize::MAX { return None; }
        let tag_d = fast_blake3_domain_hash(DOM_STR, tag_name);
        let pslot = addr + 1;
        let pv = Val64 { raw: arena.read_word(pslot) };
        let pd = merkle_hash_val(arena, syms, pslot, pv, cache, depth + 1)?;
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_VARIANT);
        h.update(&tag_d);
        h.update(&pd);
        Some(h.finalize())
    } else if kind == KIND_ORDERED_MAP {
        let cnt_u64 = header_len(hdr);
        if cnt_u64 > (usize::MAX / 2 - 2) as u64 { return None; }
        let cnt = cnt_u64 as usize;
        if arena_len - addr < 1 + 2 * cnt { return None; }
        let mut h = FastBlake3Hasher::new();
        h.update_u8(DOM_ORDERED_MAP);
        h.update_u64_le(cnt_u64);
        let mut i: usize = 0;
        while i < cnt
            invariant
                arena.wf(),
                syms.wf(),
                cache.wf(),
                depth < MAX_MERKLE_DEPTH,
                arena_len == arena.words@.len(),
                addr + 1 + 2 * cnt <= arena_len,
                i <= cnt,
            decreases cnt - i,
        {
            let ks = addr + 1 + 2 * i;
            let vs = ks + 1;
            let kd = merkle_hash_val(arena, syms, ks, Val64 { raw: arena.read_word(ks) }, cache, depth + 1)?;
            let vd = merkle_hash_val(arena, syms, vs, Val64 { raw: arena.read_word(vs) }, cache, depth + 1)?;
            h.update(&kd);
            h.update(&vd);
            i = i + 1;
        }
        Some(h.finalize())
    } else {
        None
    }
}

} // verus!