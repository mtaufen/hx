use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::hash::*;
use crate::node::*;
use crate::shape::*;
use crate::canon_key::*;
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
//   0x0A: Map / Record (canonical sorted (key_digest, val_digest) pairs!)
//   0x0B: Set (canonical sorted element digests)
//   0x0C: Variant (tag_name || payload_digest)
//   0x0D: OrderedMap (sequence of (key_digest, val_digest) preserving order)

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

pub const MAX_MERKLE_DEPTH: usize = 64;

/// Incremental cache of Merkle digests keyed by frozen `node_addr` (< `freeze_watermark`).
/// Any immutable node below `freeze_watermark` never changes, so its cached Digest32
/// remains valid forever across CoW snapshots!
pub struct MerkleCache {
    pub entries: Vec<(usize, Digest32)>,
}

impl MerkleCache {
    pub fn new() -> Self {
        MerkleCache { entries: Vec::new() }
    }

    pub fn get(&self, addr: usize) -> Option<Digest32> {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant i <= self.entries@.len(),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0 == addr {
                return Some(self.entries[i].1);
            }
            i = i + 1;
        }
        None
    }

    pub fn insert(&mut self, addr: usize, digest: Digest32) {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant i <= self.entries@.len(),
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0 == addr {
                self.entries.set(i, (addr, digest));
                return;
            }
            i = i + 1;
        }
        self.entries.push((addr, digest));
    }
}

fn push_u64_le(buf: &mut Vec<u8>, v: u64)
    requires old(buf)@.len() <= usize::MAX - 8,
    ensures final(buf)@.len() == old(buf)@.len() + 8,
{
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            buf@.len() == old(buf)@.len() + k,
            old(buf)@.len() <= usize::MAX - 8,
        decreases 8 - k,
    {
        let shift = (k * 8) as u64;
        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
        let b = ((v >> shift) & 0xFFu64) as u8;
        buf.push(b);
        k = k + 1;
    }
}

fn push_digest(buf: &mut Vec<u8>, d: &Digest32)
    requires old(buf)@.len() <= usize::MAX - 32,
    ensures final(buf)@.len() == old(buf)@.len() + 32,
{
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            buf@.len() == old(buf)@.len() + k,
            old(buf)@.len() <= usize::MAX - 32,
        decreases 32 - k,
    {
        buf.push(d[k]);
        k = k + 1;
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

/// Canonical insertion sort of `(Digest32, Digest32)` pairs by key digest (for representation-independent Map/Record hashing).
fn sort_kv_digests(pairs: &mut Vec<(Digest32, Digest32)>) {
    let n = pairs.len();
    let mut i: usize = 1;
    while i < n
        invariant
            n == pairs@.len(),
            1 <= i || n == 0,
            i <= n || n == 0,
        decreases n - i,
    {
        let mut j = i;
        while j > 0
            invariant
                n == pairs@.len(),
                j <= i && i < n,
            decreases j,
        {
            let prev = pairs[j - 1];
            let curr = pairs[j];
            if digest_cmp(&prev.0, &curr.0) > 0i8 {
                pairs.set(j - 1, curr);
                pairs.set(j, prev);
                j = j - 1;
            } else {
                break;
            }
        }
        i = i + 1;
    }
}

/// Canonical insertion sort of `Digest32` elements (for Set hashing).
fn sort_digests(items: &mut Vec<Digest32>) {
    let n = items.len();
    let mut i: usize = 1;
    while i < n
        invariant
            n == items@.len(),
            1 <= i || n == 0,
            i <= n || n == 0,
        decreases n - i,
    {
        let mut j = i;
        while j > 0
            invariant
                n == items@.len(),
                j <= i && i < n,
            decreases j,
        {
            let prev = items[j - 1];
            let curr = items[j];
            if digest_cmp(&prev, &curr) > 0i8 {
                items.set(j - 1, curr);
                items.set(j, prev);
                j = j - 1;
            } else {
                break;
            }
        }
        i = i + 1;
    }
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
        depth <= MAX_MERKLE_DEPTH,
    decreases MAX_MERKLE_DEPTH - depth,
{
    if depth >= MAX_MERKLE_DEPTH {
        return None;
    }
    match val_tag(val) {
        ValTag::Nil => Some(blake3_domain_hash(DOM_NIL, &[])),
        ValTag::Bool => {
            let b: u8 = if val_decode_bool(val) { 1u8 } else { 0u8 };
            Some(blake3_domain_hash(DOM_BOOL, &[b]))
        },
        ValTag::F64 => {
            let mut buf: Vec<u8> = Vec::with_capacity(8);
            push_u64_le(&mut buf, val.raw);
            Some(blake3_domain_hash(DOM_F64, buf.as_slice()))
        },
        ValTag::I48 => {
            let v = decode_i48(val);
            let mut buf: Vec<u8> = Vec::with_capacity(8);
            #[cfg_attr(verus_keep_ghost, verifier::truncate)]
            let vu = v as u64;
            push_u64_le(&mut buf, vu);
            Some(blake3_domain_hash(DOM_INT, buf.as_slice()))
        },
        ValTag::InlineStr => {
            let mut tmp = [0u8; 6];
            let len = decode_inline_bytes(val, &mut tmp);
            let mut buf: Vec<u8> = Vec::with_capacity(len);
            let mut i: usize = 0;
            while i < len
                invariant
                    i <= len && len <= 6,
                    buf@.len() == i,
                decreases len - i,
            {
                buf.push(tmp[i]);
                i = i + 1;
            }
            Some(blake3_domain_hash(DOM_STR, buf.as_slice()))
        },
        ValTag::InlineBin => {
            let mut tmp = [0u8; 6];
            let len = decode_inline_bytes(val, &mut tmp);
            let mut buf: Vec<u8> = Vec::with_capacity(len);
            let mut i: usize = 0;
            while i < len
                invariant
                    i <= len && len <= 6,
                    buf@.len() == i,
                decreases len - i,
            {
                buf.push(tmp[i]);
                i = i + 1;
            }
            Some(blake3_domain_hash(DOM_BIN, buf.as_slice()))
        },
        ValTag::EmptyVec => {
            let mut buf: Vec<u8> = Vec::with_capacity(8);
            push_u64_le(&mut buf, 0u64);
            Some(blake3_domain_hash(DOM_VEC, buf.as_slice()))
        },
        ValTag::EmptyMap => {
            let mut buf: Vec<u8> = Vec::with_capacity(8);
            push_u64_le(&mut buf, 0u64);
            Some(blake3_domain_hash(DOM_MAP, buf.as_slice()))
        },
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
) -> Option<Digest32>
    requires
        arena.wf(),
        syms.wf(),
        addr < arena.words@.len(),
        depth <= MAX_MERKLE_DEPTH,
    decreases MAX_MERKLE_DEPTH - depth,
{
    if depth >= MAX_MERKLE_DEPTH {
        return None;
    }
    let arena_len = arena.len();
    let hdr = arena.read_word(addr);

    if kind == KIND_I64 {
        if arena_len - addr < 2 { return None; }
        let v = arena.read_word(addr + 1);
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, v);
        Some(blake3_domain_hash(DOM_INT, buf.as_slice()))
    } else if kind == KIND_U64 {
        if arena_len - addr < 2 { return None; }
        let v = arena.read_word(addr + 1);
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, v);
        Some(blake3_domain_hash(DOM_U64, buf.as_slice()))
    } else if kind == KIND_DEC128 {
        if arena_len - addr < 3 { return None; }
        let mut buf: Vec<u8> = Vec::with_capacity(17);
        buf.push(header_flags(hdr));
        push_u64_le(&mut buf, arena.read_word(addr + 1));
        push_u64_le(&mut buf, arena.read_word(addr + 2));
        Some(blake3_domain_hash(DOM_DEC128, buf.as_slice()))
    } else if kind == KIND_BIGINT {
        let sign = header_flags(hdr);
        let limbs_u64 = header_len(hdr);
        if limbs_u64 > (usize::MAX - 2) as u64 { return None; }
        let limbs = limbs_u64 as usize;
        if arena_len - addr < 1 + limbs || limbs > (usize::MAX - 16) / 8 { return None; }
        let mut buf: Vec<u8> = Vec::with_capacity(1 + limbs * 8);
        buf.push(sign);
        let mut i: usize = 0;
        while i < limbs
            invariant
                arena.wf(),
                arena_len == arena.words@.len(),
                i <= limbs,
                limbs <= (usize::MAX - 16) / 8,
                addr + 1 + limbs <= arena_len,
                buf@.len() == 1 + i * 8,
            decreases limbs - i,
        {
            push_u64_le(&mut buf, arena.read_word(addr + 1 + i));
            i = i + 1;
        }
        Some(blake3_domain_hash(DOM_INT, buf.as_slice()))
    } else if kind == KIND_STR || kind == KIND_BIN {
        let blen_u64 = header_len(hdr);
        if blen_u64 > (usize::MAX - 8) as u64 { return None; }
        let blen = blen_u64 as usize;
        let wcount = words_for_bytes(blen);
        if arena_len - addr < 1 + wcount { return None; }
        let bytes = read_bytes_from_arena(arena, addr + 1, blen);
        let dom = if kind == KIND_STR { DOM_STR } else { DOM_BIN };
        if bytes.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(dom, bytes.as_slice()))
    } else if kind == KIND_VEC {
        let (_, total_len, _) = vec_read_meta(arena, addr)?;
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, total_len);
        let mut idx: u64 = 0;
        while idx < total_len
            invariant
                arena.wf(),
                syms.wf(),
                depth < MAX_MERKLE_DEPTH,
                idx <= total_len,
            decreases total_len - idx,
        {
            let (slot, v) = vec_get(arena, addr, idx)?;
            let d = merkle_hash_val(arena, syms, slot, v, cache, depth + 1)?;
            if buf.len() > usize::MAX - 32 { return None; }
            push_digest(&mut buf, &d);
            idx = idx + 1;
        }
        if buf.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(DOM_VEC, buf.as_slice()))
    } else if kind == KIND_SLICE_VIEW {
        let (subkind, backing_addr, start, slice_len) = slice_view_read_meta(arena, addr)?;
        if subkind == KIND_VEC {
            let mut buf: Vec<u8> = Vec::with_capacity(8);
            push_u64_le(&mut buf, slice_len);
            let mut idx: u64 = 0;
            while idx < slice_len
                invariant
                    arena.wf(),
                    syms.wf(),
                    depth < MAX_MERKLE_DEPTH,
                    idx <= slice_len,
                decreases slice_len - idx,
            {
                if start > u64::MAX - idx { return None; }
                let (slot, v) = vec_get(arena, backing_addr, start + idx)?;
                let d = merkle_hash_val(arena, syms, slot, v, cache, depth + 1)?;
                if buf.len() > usize::MAX - 32 { return None; }
                push_digest(&mut buf, &d);
                idx = idx + 1;
            }
            if buf.len() >= usize::MAX { return None; }
            Some(blake3_domain_hash(DOM_VEC, buf.as_slice()))
        } else {
            // Str / Bin slice: hash exact sliced bytes!
            let bhdr = arena.read_word(backing_addr);
            if header_kind(bhdr) != subkind { return None; }
            let blen_u64 = header_len(bhdr);
            if blen_u64 > (usize::MAX - 8) as u64 { return None; }
            if start > blen_u64 || slice_len > blen_u64 - start { return None; }
            let blen = blen_u64 as usize;
            let wcount = words_for_bytes(blen);
            if arena_len - backing_addr < 1 + wcount { return None; }
            let all_bytes = read_bytes_from_arena(arena, backing_addr + 1, blen);
            let all_len = all_bytes.len();
            let s = start as usize;
            let l = slice_len as usize;
            let mut sliced: Vec<u8> = Vec::with_capacity(l);
            let mut i: usize = 0;
            while i < l
                invariant
                    i <= l,
                    all_len == all_bytes@.len(),
                    s + l <= all_len,
                decreases l - i,
            {
                sliced.push(all_bytes[s + i]);
                i = i + 1;
            }
            let dom = if subkind == KIND_STR { DOM_STR } else { DOM_BIN };
            if sliced.len() >= usize::MAX { return None; }
            Some(blake3_domain_hash(dom, sliced.as_slice()))
        }
    } else if kind == KIND_MAP {
        let mut raw_entries: Vec<(usize, Val64, usize, Val64)> = Vec::new();
        if !hamt_collect_entries(arena, addr, 0, &mut raw_entries) {
            return None;
        }
        let mut pairs: Vec<(Digest32, Digest32)> = Vec::with_capacity(raw_entries.len());
        let mut i: usize = 0;
        while i < raw_entries.len()
            invariant
                arena.wf(),
                syms.wf(),
                depth < MAX_MERKLE_DEPTH,
                i <= raw_entries@.len(),
            decreases raw_entries@.len() - i,
        {
            let (ks, kv, vs, vv) = raw_entries[i];
            let kd = merkle_hash_val(arena, syms, ks, kv, cache, depth + 1)?;
            let vd = merkle_hash_val(arena, syms, vs, vv, cache, depth + 1)?;
            pairs.push((kd, vd));
            i = i + 1;
        }
        sort_kv_digests(&mut pairs);
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, pairs.len() as u64);
        let mut j: usize = 0;
        while j < pairs.len()
            invariant j <= pairs@.len(),
            decreases pairs@.len() - j,
        {
            if buf.len() > usize::MAX - 64 { return None; }
            push_digest(&mut buf, &pairs[j].0);
            push_digest(&mut buf, &pairs[j].1);
            j = j + 1;
        }
        if buf.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(DOM_MAP, buf.as_slice()))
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
            let kd = blake3_domain_hash(DOM_STR, name);
            let vslot = addr + 2 + i;
            let vv = Val64 { raw: arena.read_word(vslot) };
            let vd = merkle_hash_val(arena, syms, vslot, vv, cache, depth + 1)?;
            pairs.push((kd, vd));
            i = i + 1;
        }
        sort_kv_digests(&mut pairs);
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, pairs.len() as u64);
        let mut j: usize = 0;
        while j < pairs.len()
            invariant j <= pairs@.len(),
            decreases pairs@.len() - j,
        {
            if buf.len() > usize::MAX - 64 { return None; }
            push_digest(&mut buf, &pairs[j].0);
            push_digest(&mut buf, &pairs[j].1);
            j = j + 1;
        }
        if buf.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(DOM_MAP, buf.as_slice()))
    } else if kind == KIND_SET {
        // Set stores HAMT-style or flat array of unique keys:
        // Word 0: pack_header(KIND_SET, 0, count)
        // Words 1..1+count: Val64 elements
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
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, items.len() as u64);
        let mut j: usize = 0;
        while j < items.len()
            invariant j <= items@.len(),
            decreases items@.len() - j,
        {
            if buf.len() > usize::MAX - 32 { return None; }
            push_digest(&mut buf, &items[j]);
            j = j + 1;
        }
        if buf.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(DOM_SET, buf.as_slice()))
    } else if kind == KIND_VARIANT {
        // Word 0: pack_header(KIND_VARIANT, 0, tag_sym_id)
        // Word 1: payload Val64
        if arena_len - addr < 2 { return None; }
        let sid_u64 = header_len(hdr);
        if sid_u64 > 0xFFFF_FFFFu64 { return None; }
        let tag_name = match syms.get_name(sid_u64 as u32) {
            Some(n) => n,
            None => return None,
        };
        if tag_name.len() >= usize::MAX { return None; }
        let tag_d = blake3_domain_hash(DOM_STR, tag_name);
        let pslot = addr + 1;
        let pv = Val64 { raw: arena.read_word(pslot) };
        let pd = merkle_hash_val(arena, syms, pslot, pv, cache, depth + 1)?;
        let mut buf: Vec<u8> = Vec::with_capacity(64);
        push_digest(&mut buf, &tag_d);
        push_digest(&mut buf, &pd);
        Some(blake3_domain_hash(DOM_VARIANT, buf.as_slice()))
    } else if kind == KIND_ORDERED_MAP {
        // Word 0: pack_header(KIND_ORDERED_MAP, 0, count)
        // Words 1 .. 1 + 2*count: (key: Val64, val: Val64) in insertion order
        let cnt_u64 = header_len(hdr);
        if cnt_u64 > (usize::MAX / 2 - 2) as u64 { return None; }
        let cnt = cnt_u64 as usize;
        if arena_len - addr < 1 + 2 * cnt { return None; }
        let mut buf: Vec<u8> = Vec::with_capacity(8);
        push_u64_le(&mut buf, cnt_u64);
        let mut i: usize = 0;
        while i < cnt
            invariant
                arena.wf(),
                syms.wf(),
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
            if buf.len() > usize::MAX - 64 { return None; }
            push_digest(&mut buf, &kd);
            push_digest(&mut buf, &vd);
            i = i + 1;
        }
        if buf.len() >= usize::MAX { return None; }
        Some(blake3_domain_hash(DOM_ORDERED_MAP, buf.as_slice()))
    } else {
        None
    }
}

} // verus!
