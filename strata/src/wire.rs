use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::hash::*;
use crate::node::*;
use crate::shape::*;
use crate::canon_key::*;
use crate::hamt::*;
use crate::vec_trie::*;
use crate::merkle::*;

verus! {

// ============================================================================
// Canonical Vacuum, Strictly-Backward Wire Codec & Anti-DAG-Bomb Validator
// ============================================================================

pub const WIRE_MAGIC: [u8; 8] = [b'S', b'T', b'R', b'A', b'T', b'A', b'0', b'1'];
pub const MAX_WIRE_DEPTH: usize = 64;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct WireBudget {
    pub max_expanded_nodes: u64,
    pub max_depth: u32,
    pub max_arena_words: usize,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct WireStats {
    pub node_count: usize,
    pub expanded_nodes: u64,
    pub max_depth: u32,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum WireIntegrityMode {
    /// Compute / verify both per-node canonical BLAKE3 Merkle root and whole-frame BLAKE3 MAC.
    FullMerkleAndMac,
    /// Compute / verify whole-frame BLAKE3 MAC only (skips per-node Merkle hashing).
    MacOnly,
    /// Skip all BLAKE3 cryptographic hashing (zero-filled 64B trailer on export;
    /// still enforces magic, bounds, symbols, and O(N) Anti-DAG-Bomb validation on import).
    NoHash,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum WireError {
    BadMagic,
    Truncated,
    IntegrityMismatch,
    MerkleMismatch,
    ForwardOrCyclicRef,
    KindMismatch,
    OutOfBounds,
    DagBombRejected,
    DepthExceeded,
    MalformedNode,
}

fn push_u32_le(buf: &mut Vec<u8>, v: u32)
    requires old(buf)@.len() <= usize::MAX - 4,
    ensures final(buf)@.len() == old(buf)@.len() + 4,
{
    buf.push((v & 0xFFu32) as u8);
    buf.push(((v >> 8u32) & 0xFFu32) as u8);
    buf.push(((v >> 16u32) & 0xFFu32) as u8);
    buf.push(((v >> 24u32) & 0xFFu32) as u8);
}

fn push_u64_wire(buf: &mut Vec<u8>, v: u64)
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

fn read_u32_wire(data: &[u8], off: usize) -> (v: u32)
    requires
        off <= usize::MAX - 4,
        off + 4 <= data@.len(),
{
    (data[off] as u32)
        | ((data[off + 1] as u32) << 8u32)
        | ((data[off + 2] as u32) << 16u32)
        | ((data[off + 3] as u32) << 24u32)
}

fn read_u64_wire(data: &[u8], off: usize) -> (v: u64)
    requires
        off <= usize::MAX - 8,
        off + 8 <= data@.len(),
{
    let mut v: u64 = 0u64;
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            off <= usize::MAX - 8,
            off + 8 <= data@.len(),
        decreases 8 - k,
    {
        let shift = (k * 8) as u64;
        v = v | ((data[off + k] as u64) << shift);
        k = k + 1;
    }
    v
}

/// Helper: sort `u32` symbol IDs with parallel `Val64` values (insertion sort) for canonical Shape creation.
fn sort_shape_fields(pairs: &mut Vec<(u32, Val64)>)
    ensures
        final(pairs)@.len() == old(pairs)@.len(),
{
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
            if prev.0 > curr.0 {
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

/// Allocate a byte-backed heap string or binary (or inline if <= 6 bytes) into `dst`.
pub fn alloc_canonical_bytes(
    dst: &mut Arena,
    kind: u8,
    bytes: &[u8],
) -> (res: Option<(usize, Val64)>)
    requires
        old(dst).wf(),
        kind == KIND_STR || kind == KIND_BIN,
        bytes@.len() <= 0x0000_FFFF_FFFF_FFFFnat,
        bytes@.len() <= usize::MAX - 16,
        old(dst).words@.len() <= usize::MAX - 16 - spec_words_for_bytes(bytes@.len() as nat),
    ensures
        final(dst).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((base, v)) => {
                (spec_val_tag(v.raw) != ValTag::Ref44 ==> base == 0)
                && (spec_val_tag(v.raw) == ValTag::Ref44 ==> base < final(dst).words@.len())
            },
            None => true,
        },
{
    if bytes.len() <= 6 {
        let v = if kind == KIND_STR { encode_inline_str(bytes) } else { encode_inline_bin(bytes) };
        return Some((0usize, v));
    }
    let wcount = words_for_bytes(bytes.len());
    let addr = dst.alloc_words(1 + wcount);
    let dst_len = dst.len();
    dst.write_word_mutable(addr, pack_header(kind, 0u8, bytes.len() as u64));
    assert(addr + 1 + wcount <= dst_len);
    write_bytes_to_arena(dst, addr + 1, bytes);
    let r = make_rel_ref(kind, addr, addr)?;
    Some((addr, r))
}

/// Canonical Post-Order Deep Clone (`canonical_clone_val`):
/// Copies only live reachable data from `(src, src_syms)` into `(dst, dst_syms)`.
/// Guarantees:
/// 1. Every child is emitted into `dst` strictly BEFORE its parent (`target < parent_addr`).
/// 2. Zero dead slack, zero tombstones, zero unreferenced symbols, zero unmaterialized byte slices.
/// 3. Returned `(base, val)` can be rebased onto the final root trailer slot with strictly backward Ref44!
#[cfg_attr(verus_keep_ghost, verifier::rlimit(120))]
pub fn canonical_clone_val(
    src: &Arena,
    src_syms: &SymbolTable,
    dst: &mut Arena,
    dst_syms: &mut SymbolTable,
    dst_shapes: &mut ShapeCache,
    slot_base: usize,
    val: Val64,
    depth: usize,
) -> (res: Option<(usize, Val64)>)
    requires
        src.wf(),
        src_syms.wf(),
        old(dst).wf(),
        old(dst_syms).wf(),
        old(dst_shapes).wf(),
        depth <= MAX_WIRE_DEPTH,
        old(dst).words@.len() <= usize::MAX / 2,
    ensures
        final(dst).wf(),
        final(dst_syms).wf(),
        final(dst_shapes).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((base, v)) => {
                (spec_val_tag(v.raw) != ValTag::Ref44 ==> base == 0)
                && (spec_val_tag(v.raw) == ValTag::Ref44 ==> base < final(dst).words@.len())
            },
            None => true,
        },
    decreases (MAX_WIRE_DEPTH - depth) as int, 1nat,
{
    if depth >= MAX_WIRE_DEPTH {
        return None;
    }
    if dst.len() > usize::MAX / 2 - 1024 {
        return None;
    }
    match val_tag(val) {
        ValTag::Nil | ValTag::Bool | ValTag::I48 | ValTag::InlineStr | ValTag::InlineBin
        | ValTag::EmptyVec | ValTag::EmptyMap => Some((0usize, val)),
        ValTag::F64 => Some((0usize, canonicalize_f64_bits(val.raw))),
        ValTag::Tombstone | ValTag::Invalid => None,
        ValTag::Ref44 => {
            let src_len = src.len();
            if slot_base >= src_len { return None; }
            let (kind, rel) = decode_ref44(val);
            let saddr = resolve_rel_addr(slot_base, rel, src_len, false)?;
            let hdr = src.read_word(saddr);
            if header_kind(hdr) != kind { return None; }

            if kind == KIND_I64 {
                if src_len - saddr < 2 { return None; }
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let raw_i = src.read_word(saddr + 1) as i64;
                if raw_i >= I48_MIN && raw_i <= I48_MAX {
                    return Some((0usize, encode_i48(raw_i)));
                }
                if dst.len() > usize::MAX - 2 { return None; }
                let addr = dst.alloc_words(2);
                let dst_len = dst.len();
                assert(addr + 2 <= dst_len && dst_len <= usize::MAX);
                let slot1 = addr + 1;
                dst.write_word_mutable(addr, pack_header(KIND_I64, 0u8, 1u64));
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let raw_u = raw_i as u64;
                dst.write_word_mutable(slot1, raw_u);
                let r = make_rel_ref(KIND_I64, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_U64 {
                if src_len - saddr < 2 { return None; }
                if dst.len() > usize::MAX - 2 { return None; }
                let raw_u = src.read_word(saddr + 1);
                let addr = dst.alloc_words(2);
                let dst_len = dst.len();
                assert(addr + 2 <= dst_len && dst_len <= usize::MAX);
                dst.write_word_mutable(addr, pack_header(KIND_U64, 0u8, 1u64));
                dst.write_word_mutable(addr + 1, raw_u);
                let r = make_rel_ref(KIND_U64, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_DEC128 {
                if src_len - saddr < 3 { return None; }
                if dst.len() > usize::MAX - 3 { return None; }
                let addr = dst.alloc_words(3);
                let dst_len = dst.len();
                assert(addr + 3 <= dst_len && dst_len <= usize::MAX);
                dst.write_word_mutable(addr, pack_header(KIND_DEC128, header_flags(hdr), 2u64));
                dst.write_word_mutable(addr + 1, src.read_word(saddr + 1));
                dst.write_word_mutable(addr + 2, src.read_word(saddr + 2));
                let r = make_rel_ref(KIND_DEC128, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_BIGINT {
                let limbs_u64 = header_len(hdr);
                if limbs_u64 > 4096u64 { return None; }
                let limbs = limbs_u64 as usize;
                if src_len - saddr < 1 + limbs { return None; }
                let addr = dst.alloc_words(1 + limbs);
                dst.write_word_mutable(addr, hdr);
                let mut i: usize = 0;
                let dst_len = dst.len();
                while i < limbs
                    invariant
                        src.wf(),
                        dst.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst_len == dst.words@.len(),
                        dst_len >= old(dst).words@.len(),
                        src_len == src.words@.len(),
                        saddr + 1 + limbs <= src_len,
                        addr + 1 + limbs <= dst_len,
                        dst.freeze_watermark <= addr,
                        i <= limbs,
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases limbs - i,
                {
                    dst.write_word_mutable(addr + 1 + i, src.read_word(saddr + 1 + i));
                    i = i + 1;
                }
                let r = make_rel_ref(KIND_BIGINT, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_STR || kind == KIND_BIN {
                let bytes = read_str_or_bin_bytes(src, slot_base, val)?;
                let blen = bytes.len();
                if blen > 16777216usize { return None; }
                let wcount = words_for_bytes(blen);
                if dst.len() > usize::MAX / 2 - 16 - wcount { return None; }
                alloc_canonical_bytes(dst, kind, bytes.as_slice())
            } else if kind == KIND_SLICE_VIEW {
                let (subkind, backing_addr, start, slice_len) = slice_view_read_meta(src, saddr)?;
                if subkind == KIND_STR || subkind == KIND_BIN {
                    let bhdr = src.read_word(backing_addr);
                    if header_kind(bhdr) != subkind { return None; }
                    let blen_u64 = header_len(bhdr);
                    if blen_u64 > 16777216u64 || start > blen_u64 || slice_len > blen_u64 - start {
                        return None;
                    }
                    let b_wc = words_for_bytes(blen_u64 as usize);
                    if src_len - backing_addr < 1 + b_wc { return None; }
                    let all_bytes = read_bytes_from_arena(src, backing_addr + 1, blen_u64 as usize);
                    let all_len = all_bytes.len();
                    let s = start as usize;
                    let l = slice_len as usize;
                    let mut sliced: Vec<u8> = Vec::with_capacity(l);
                    let mut i: usize = 0;
                    while i < l
                        invariant
                            i <= l,
                            sliced@.len() == i,
                            all_len == all_bytes@.len(),
                            s + l <= all_len,
                        decreases l - i,
                    {
                        sliced.push(all_bytes[s + i]);
                        i = i + 1;
                    }
                    let wcount = words_for_bytes(l);
                    if dst.len() > usize::MAX / 2 - 16 - wcount { return None; }
                    return alloc_canonical_bytes(dst, subkind, sliced.as_slice());
                }
                // Materialize Vec slice into canonical Vec
                if slice_len == 0 {
                    return Some((0usize, val_empty_vec()));
                }
                if slice_len > 1048576u64 { return None; }
                let mut items: Vec<(usize, Val64)> = Vec::with_capacity(slice_len as usize);
                let mut idx: u64 = 0;
                while idx < slice_len
                    invariant
                        src.wf(),
                        src_syms.wf(),
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.words@.len() >= old(dst).words@.len(),
                        depth < MAX_WIRE_DEPTH,
                        idx <= slice_len,
                        items@.len() == idx,
                        forall |k: int| 0 <= k < items@.len() ==> (
                            spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
                        ) && (
                            spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < dst.words@.len()
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases slice_len - idx,
                {
                    if start > u64::MAX - idx { return None; }
                    let (eslot, eval) = vec_get(src, backing_addr, start + idx)?;
                    if dst.len() > usize::MAX / 2 { return None; }
                    let cloned = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, eslot, eval, depth + 1)?;
                    items.push(cloned);
                    idx = idx + 1;
                }
                if dst.len() > usize::MAX / 2 { return None; }
                build_canonical_vec(dst, items.as_slice())
            } else if kind == KIND_VEC {
                let (_, total_len, _) = vec_read_meta(src, saddr)?;
                if total_len > 1048576u64 { return None; }
                let mut items: Vec<(usize, Val64)> = Vec::with_capacity(total_len as usize);
                let mut idx: u64 = 0;
                while idx < total_len
                    invariant
                        src.wf(),
                        src_syms.wf(),
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.words@.len() >= old(dst).words@.len(),
                        depth < MAX_WIRE_DEPTH,
                        idx <= total_len,
                        items@.len() == idx,
                        forall |k: int| 0 <= k < items@.len() ==> (
                            spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
                        ) && (
                            spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < dst.words@.len()
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases total_len - idx,
                {
                    let (eslot, eval) = vec_get(src, saddr, idx)?;
                    if dst.len() > usize::MAX / 2 { return None; }
                    let cloned = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, eslot, eval, depth + 1)?;
                    items.push(cloned);
                    idx = idx + 1;
                }
                if dst.len() > usize::MAX / 2 { return None; }
                build_canonical_vec(dst, items.as_slice())
            } else if kind == KIND_MAP {
                let mut raw_entries: Vec<(usize, Val64, usize, Val64)> = Vec::new();
                if !hamt_collect_entries(src, saddr, 0, &mut raw_entries) {
                    return None;
                }
                if raw_entries.len() == 0 {
                    return Some((0usize, val_empty_map()));
                }
                if raw_entries.len() > 1048576usize {
                    return None;
                }
                let mut cloned_entries: Vec<(u32, usize, Val64, usize, Val64)> = Vec::with_capacity(raw_entries.len());
                let mut i: usize = 0;
                while i < raw_entries.len()
                    invariant
                        src.wf(),
                        src_syms.wf(),
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.words@.len() >= old(dst).words@.len(),
                        depth < MAX_WIRE_DEPTH,
                        i <= raw_entries@.len(),
                        cloned_entries@.len() == i,
                        forall |k: int| 0 <= k < cloned_entries@.len() ==> (
                            (spec_val_tag(cloned_entries@[k].2.raw) != ValTag::Ref44 ==> cloned_entries@[k].1 == 0)
                            && (spec_val_tag(cloned_entries@[k].2.raw) == ValTag::Ref44 ==> cloned_entries@[k].1 < dst.words@.len())
                            && (spec_val_tag(cloned_entries@[k].4.raw) != ValTag::Ref44 ==> cloned_entries@[k].3 == 0)
                            && (spec_val_tag(cloned_entries@[k].4.raw) == ValTag::Ref44 ==> cloned_entries@[k].3 < dst.words@.len())
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases raw_entries@.len() - i,
                {
                    let (ks, kv, vs, vv) = raw_entries[i];
                    if dst.len() > usize::MAX / 2 { return None; }
                    let (ck_base, ck) = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, ks, kv, depth + 1)?;
                    if dst.len() > usize::MAX / 2 { return None; }
                    let (cv_base, cv) = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, vs, vv, depth + 1)?;
                    let kh = val_key_hash(dst, ck_base, ck);
                    cloned_entries.push((kh, ck_base, ck, cv_base, cv));
                    i = i + 1;
                }
                if dst.len() > usize::MAX / 2 - 1024 { return None; }
                let root_addr = build_canonical_hamt(dst, cloned_entries.as_slice(), 0u8)?;
                let r = make_rel_ref(KIND_MAP, root_addr, root_addr)?;
                Some((root_addr, r))
            } else if kind == KIND_RECORD {
                let fcnt_u64 = header_len(hdr);
                if fcnt_u64 > 65535u64 { return None; }
                let fcnt = fcnt_u64 as usize;
                if src_len - saddr < 2 + fcnt { return None; }
                let sref = Val64 { raw: src.read_word(saddr + 1) };
                let (skind, srel) = match val_tag(sref) {
                    ValTag::Ref44 => decode_ref44(sref),
                    _ => return None,
                };
                if skind != KIND_SHAPE { return None; }
                let shape_addr = resolve_rel_addr(saddr + 1, srel, src_len, false)?;
                let shdr = src.read_word(shape_addr);
                if header_kind(shdr) != KIND_SHAPE || header_len(shdr) != fcnt_u64 { return None; }
                if src_len - shape_addr < 2 + fcnt { return None; }

                // Clone field values BEFORE shape & record so all offsets are strictly backward!
                let mut fields: Vec<(u32, usize, Val64)> = Vec::with_capacity(fcnt);
                let mut i: usize = 0;
                while i < fcnt
                    invariant
                        src.wf(),
                        src_syms.wf(),
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.words@.len() >= old(dst).words@.len(),
                        src_len == src.words@.len(),
                        shape_addr + 2 + fcnt <= src_len,
                        saddr + 2 + fcnt <= src_len,
                        depth < MAX_WIRE_DEPTH,
                        i <= fcnt,
                        fields@.len() == i,
                        forall |k: int| 0 <= k < fields@.len() ==> (
                            spec_val_tag(fields@[k].2.raw) != ValTag::Ref44 ==> fields@[k].1 == 0
                        ) && (
                            spec_val_tag(fields@[k].2.raw) == ValTag::Ref44 ==> fields@[k].1 < dst.words@.len()
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases fcnt - i,
                {
                    let old_sid_u64 = src.read_word(shape_addr + 2 + i);
                    if old_sid_u64 > 0xFFFF_FFFFu64 { return None; }
                    let name = match src_syms.get_name(old_sid_u64 as u32) {
                        Some(n) => n,
                        None => return None,
                    };
                    let new_sid = match dst_syms.intern(name) {
                        Some(id) => id,
                        None => return None,
                    };
                    if dst.len() > usize::MAX / 2 { return None; }
                    let (vb, vv) = canonical_clone_val(
                        src, src_syms, dst, dst_syms, dst_shapes, saddr + 2 + i, Val64 { raw: src.read_word(saddr + 2 + i) }, depth + 1,
                    )?;
                    fields.push((new_sid, vb, vv));
                    i = i + 1;
                }
                if dst.len() > usize::MAX / 2 { return None; }
                build_canonical_record(dst, dst_shapes, fields.as_slice())
            } else if kind == KIND_SET {
                let (cnt_u64, items) = canonical_clone_collect_set(src, src_syms, dst, dst_syms, dst_shapes, saddr, hdr, depth)?;
                if items.len() == 0 {
                    // Empty set has 0 elements
                }
                let cnt = items.len();
                if dst.len() > usize::MAX - 1 - cnt { return None; }
                let addr = dst.alloc_words(1 + cnt);
                let dst_len = dst.len();
                dst.write_word_mutable(addr, pack_header(KIND_SET, 0u8, cnt_u64));
                let mut j: usize = 0;
                while j < cnt
                    invariant
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.freeze_watermark <= addr,
                        dst_len == dst.words@.len(),
                        dst_len >= old(dst).words@.len(),
                        addr + 1 + cnt <= dst_len,
                        cnt == items@.len(),
                        j <= cnt,
                        forall |k: int| 0 <= k < items@.len() ==> (
                            spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
                        ) && (
                            spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < dst_len
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases cnt - j,
                {
                    let (eb, ev) = items[j];
                    let rv = if val_tag(ev) == ValTag::Ref44 {
                        rebase_val64(ev, eb, addr + 1 + j, dst_len, false)?
                    } else { ev };
                    dst.write_word_mutable(addr + 1 + j, rv.raw);
                    j = j + 1;
                }
                let r = make_rel_ref(KIND_SET, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_VARIANT {
                if src_len - saddr < 2 { return None; }
                let old_sid_u64 = header_len(hdr);
                if old_sid_u64 > 0xFFFF_FFFFu64 { return None; }
                let tag_name = match src_syms.get_name(old_sid_u64 as u32) {
                    Some(n) => n,
                    None => return None,
                };
                let new_sid = match dst_syms.intern(tag_name) {
                    Some(id) => id,
                    None => return None,
                };
                if dst.len() > usize::MAX / 2 { return None; }
                let (pb, pv) = canonical_clone_val(
                    src, src_syms, dst, dst_syms, dst_shapes, saddr + 1, Val64 { raw: src.read_word(saddr + 1) }, depth + 1,
                )?;
                if dst.len() > usize::MAX - 2 { return None; }
                let addr = dst.alloc_words(2);
                let dst_len = dst.len();
                let rv = if val_tag(pv) == ValTag::Ref44 {
                    rebase_val64(pv, pb, addr + 1, dst_len, false)?
                } else { pv };
                dst.write_word_mutable(addr, pack_header(KIND_VARIANT, 0u8, new_sid as u64));
                dst.write_word_mutable(addr + 1, rv.raw);
                let r = make_rel_ref(KIND_VARIANT, addr, addr)?;
                Some((addr, r))
            } else if kind == KIND_ORDERED_MAP {
                let (cnt_u64, pairs) = canonical_clone_collect_ordered_map(src, src_syms, dst, dst_syms, dst_shapes, saddr, hdr, depth)?;
                let cnt = pairs.len();
                if dst.len() > usize::MAX - 1 - 2 * cnt { return None; }
                let addr = dst.alloc_words(1 + 2 * cnt);
                let dst_len = dst.len();
                dst.write_word_mutable(addr, pack_header(KIND_ORDERED_MAP, 0u8, cnt_u64));
                let mut j: usize = 0;
                while j < cnt
                    invariant
                        dst.wf(),
                        dst_syms.wf(),
                        dst_shapes.wf(),
                        dst.freeze_watermark == old(dst).freeze_watermark,
                        dst.freeze_watermark <= addr,
                        dst_len == dst.words@.len(),
                        dst_len >= old(dst).words@.len(),
                        addr + 1 + 2 * cnt <= dst_len,
                        cnt == pairs@.len(),
                        j <= cnt,
                        forall |k: int| 0 <= k < pairs@.len() ==> (
                            (spec_val_tag(pairs@[k].1.raw) != ValTag::Ref44 ==> pairs@[k].0 == 0)
                            && (spec_val_tag(pairs@[k].1.raw) == ValTag::Ref44 ==> pairs@[k].0 < dst_len)
                            && (spec_val_tag(pairs@[k].3.raw) != ValTag::Ref44 ==> pairs@[k].2 == 0)
                            && (spec_val_tag(pairs@[k].3.raw) == ValTag::Ref44 ==> pairs@[k].2 < dst_len)
                        ),
                        forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    decreases cnt - j,
                {
                    let (kb, kv, vb, vv) = pairs[j];
                    let rk = if val_tag(kv) == ValTag::Ref44 {
                        rebase_val64(kv, kb, addr + 1 + 2 * j, dst_len, false)?
                    } else { kv };
                    let rv = if val_tag(vv) == ValTag::Ref44 {
                        rebase_val64(vv, vb, addr + 1 + 2 * j + 1, dst_len, false)?
                    } else { vv };
                    dst.write_word_mutable(addr + 1 + 2 * j, rk.raw);
                    dst.write_word_mutable(addr + 1 + 2 * j + 1, rv.raw);
                    j = j + 1;
                }
                let r = make_rel_ref(KIND_ORDERED_MAP, addr, addr)?;
                Some((addr, r))
            } else {
                None
            }
        },
    }
}

fn canonical_clone_collect_set(
    src: &Arena,
    src_syms: &SymbolTable,
    dst: &mut Arena,
    dst_syms: &mut SymbolTable,
    dst_shapes: &mut ShapeCache,
    saddr: usize,
    hdr: u64,
    depth: usize,
) -> (res: Option<(u64, Vec<(usize, Val64)>)>)
    requires
        src.wf(),
        src_syms.wf(),
        old(dst).wf(),
        old(dst_syms).wf(),
        old(dst_shapes).wf(),
        depth < MAX_WIRE_DEPTH,
        saddr < src.words@.len(),
        old(dst).words@.len() <= usize::MAX / 2,
    ensures
        final(dst).wf(),
        final(dst_syms).wf(),
        final(dst_shapes).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((cnt_u64, items)) => {
                cnt_u64 <= 65535u64
                && items@.len() == cnt_u64 as nat
                && forall |k: int| 0 <= k < items@.len() ==> (
                    spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
                ) && (
                    spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < final(dst).words@.len()
                )
            },
            None => true,
        },
    decreases MAX_WIRE_DEPTH - depth, 0nat,
{
    let src_len = src.len();
    let cnt_u64 = header_len(hdr);
    if cnt_u64 > 65535u64 { return None; }
    let cnt = cnt_u64 as usize;
    if src_len - saddr < 1 + cnt { return None; }
    let mut items: Vec<(usize, Val64)> = Vec::with_capacity(cnt);
    let mut i: usize = 0;
    while i < cnt
        invariant
            src.wf(),
            src_syms.wf(),
            dst.wf(),
            dst_syms.wf(),
            dst_shapes.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            src_len == src.words@.len(),
            saddr + 1 + cnt <= src_len,
            depth < MAX_WIRE_DEPTH,
            i <= cnt,
            items@.len() == i,
            forall |k: int| 0 <= k < items@.len() ==> (
                spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
            ) && (
                spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < dst.words@.len()
            ),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases cnt - i,
    {
        if dst.len() > usize::MAX / 2 { return None; }
        let es = saddr + 1 + i;
        let ev = Val64 { raw: src.read_word(es) };
        let cloned = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, es, ev, depth + 1)?;
        items.push(cloned);
        i = i + 1;
    }
    Some((cnt_u64, items))
}

fn canonical_clone_collect_ordered_map(
    src: &Arena,
    src_syms: &SymbolTable,
    dst: &mut Arena,
    dst_syms: &mut SymbolTable,
    dst_shapes: &mut ShapeCache,
    saddr: usize,
    hdr: u64,
    depth: usize,
) -> (res: Option<(u64, Vec<(usize, Val64, usize, Val64)>)>)
    requires
        src.wf(),
        src_syms.wf(),
        old(dst).wf(),
        old(dst_syms).wf(),
        old(dst_shapes).wf(),
        depth < MAX_WIRE_DEPTH,
        saddr < src.words@.len(),
        old(dst).words@.len() <= usize::MAX / 2,
    ensures
        final(dst).wf(),
        final(dst_syms).wf(),
        final(dst_shapes).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((cnt_u64, pairs)) => {
                cnt_u64 <= 65535u64
                && pairs@.len() == cnt_u64 as nat
                && forall |k: int| 0 <= k < pairs@.len() ==> (
                    (spec_val_tag(pairs@[k].1.raw) != ValTag::Ref44 ==> pairs@[k].0 == 0)
                    && (spec_val_tag(pairs@[k].1.raw) == ValTag::Ref44 ==> pairs@[k].0 < final(dst).words@.len())
                    && (spec_val_tag(pairs@[k].3.raw) != ValTag::Ref44 ==> pairs@[k].2 == 0)
                    && (spec_val_tag(pairs@[k].3.raw) == ValTag::Ref44 ==> pairs@[k].2 < final(dst).words@.len())
                )
            },
            None => true,
        },
    decreases MAX_WIRE_DEPTH - depth, 0nat,
{
    let src_len = src.len();
    let cnt_u64 = header_len(hdr);
    if cnt_u64 > 65535u64 { return None; }
    let cnt = cnt_u64 as usize;
    if src_len - saddr < 1 + 2 * cnt { return None; }
    let mut pairs: Vec<(usize, Val64, usize, Val64)> = Vec::with_capacity(cnt);
    let mut i: usize = 0;
    while i < cnt
        invariant
            src.wf(),
            src_syms.wf(),
            dst.wf(),
            dst_syms.wf(),
            dst_shapes.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            src_len == src.words@.len(),
            saddr + 1 + 2 * cnt <= src_len,
            depth < MAX_WIRE_DEPTH,
            i <= cnt,
            pairs@.len() == i,
            forall |k: int| 0 <= k < pairs@.len() ==> (
                (spec_val_tag(pairs@[k].1.raw) != ValTag::Ref44 ==> pairs@[k].0 == 0)
                && (spec_val_tag(pairs@[k].1.raw) == ValTag::Ref44 ==> pairs@[k].0 < dst.words@.len())
                && (spec_val_tag(pairs@[k].3.raw) != ValTag::Ref44 ==> pairs@[k].2 == 0)
                && (spec_val_tag(pairs@[k].3.raw) == ValTag::Ref44 ==> pairs@[k].2 < dst.words@.len())
            ),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases cnt - i,
    {
        let ks = saddr + 1 + 2 * i;
        let vs = ks + 1;
        if dst.len() > usize::MAX / 2 { return None; }
        let (kb, kv) = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, ks, Val64 { raw: src.read_word(ks) }, depth + 1)?;
        if dst.len() > usize::MAX / 2 { return None; }
        let (vb, vv) = canonical_clone_val(src, src_syms, dst, dst_syms, dst_shapes, vs, Val64 { raw: src.read_word(vs) }, depth + 1)?;
        pairs.push((kb, kv, vb, vv));
        i = i + 1;
    }
    Some((cnt_u64, pairs))
}

#[cfg_attr(verus_keep_ghost, verifier::rlimit(25))]
fn build_canonical_hamt(
    dst: &mut Arena,
    entries: &[(u32, usize, Val64, usize, Val64)],
    shift: u8,
) -> (res: Option<usize>)
    requires
        old(dst).wf(),
        old(dst).words@.len() <= usize::MAX / 2,
        shift <= 32,
        entries@.len() >= 1,
        entries@.len() <= 1048576,
        forall |k: int| 0 <= k < entries@.len() ==> (
            (spec_val_tag(entries@[k].2.raw) != ValTag::Ref44 ==> entries@[k].1 == 0)
            && (spec_val_tag(entries@[k].2.raw) == ValTag::Ref44 ==> entries@[k].1 < old(dst).words@.len())
            && (spec_val_tag(entries@[k].4.raw) != ValTag::Ref44 ==> entries@[k].3 == 0)
            && (spec_val_tag(entries@[k].4.raw) == ValTag::Ref44 ==> entries@[k].3 < old(dst).words@.len())
        ),
    ensures
        final(dst).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some(addr) => addr < final(dst).words@.len(),
            None => true,
        },
    decreases 32 - shift,
{
    let n = entries.len();
    if shift == 32u8 {
        if n > 16 || dst.len() > usize::MAX - 2 - 2 * n {
            return None;
        }
        let words_needed = 2 + 2 * n;
        let addr = dst.alloc_words(words_needed);
        let dst_len = dst.len();
        dst.write_word_mutable(addr, pack_header(KIND_MAP, 32u8, n as u64));
        dst.write_word_mutable(addr + 1, 0u64);
        let mut i: usize = 0;
        while i < n
            invariant
                dst.wf(),
                dst.freeze_watermark == old(dst).freeze_watermark,
                dst.freeze_watermark <= addr,
                dst_len == dst.words@.len(),
                dst_len >= old(dst).words@.len(),
                addr + 2 + 2 * n <= dst_len,
                n == entries@.len(),
                i <= n,
                forall |k: int| 0 <= k < entries@.len() ==> (
                    (spec_val_tag(entries@[k].2.raw) != ValTag::Ref44 ==> entries@[k].1 == 0)
                    && (spec_val_tag(entries@[k].2.raw) == ValTag::Ref44 ==> entries@[k].1 < dst_len)
                    && (spec_val_tag(entries@[k].4.raw) != ValTag::Ref44 ==> entries@[k].3 == 0)
                    && (spec_val_tag(entries@[k].4.raw) == ValTag::Ref44 ==> entries@[k].3 < dst_len)
                ),
                forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
            decreases n - i,
        {
            let (_, kb, kv, vb, vv) = entries[i];
            let kslot = addr + 2 + 2 * i;
            let vslot = kslot + 1;
            let rk = if val_tag(kv) == ValTag::Ref44 { rebase_val64(kv, kb, kslot, dst_len, false)? } else { kv };
            let rv = if val_tag(vv) == ValTag::Ref44 { rebase_val64(vv, vb, vslot, dst_len, false)? } else { vv };
            dst.write_word_mutable(kslot, rk.raw);
            dst.write_word_mutable(vslot, rv.raw);
            i = i + 1;
        }
        return Some(addr);
    }

    let mut lmask: u16 = 0u16;
    let mut bmask: u16 = 0u16;
    let mut leaves: Vec<(usize, Val64, usize, Val64)> = Vec::new();
    let mut branches: Vec<usize> = Vec::new();
    let mut b: u8 = 0u8;
    while b < 16u8
        invariant
            dst.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            shift < 32u8,
            b <= 16u8,
            n == entries@.len() && n <= 1048576,
            leaves@.len() <= b as usize,
            branches@.len() <= b as usize,
            forall |k: int| 0 <= k < entries@.len() ==> (
                (spec_val_tag(entries@[k].2.raw) != ValTag::Ref44 ==> entries@[k].1 == 0)
                && (spec_val_tag(entries@[k].2.raw) == ValTag::Ref44 ==> entries@[k].1 < old(dst).words@.len())
                && (spec_val_tag(entries@[k].4.raw) != ValTag::Ref44 ==> entries@[k].3 == 0)
                && (spec_val_tag(entries@[k].4.raw) == ValTag::Ref44 ==> entries@[k].3 < old(dst).words@.len())
            ),
            forall |k: int| 0 <= k < leaves@.len() ==> (
                (spec_val_tag(leaves@[k].1.raw) != ValTag::Ref44 ==> leaves@[k].0 == 0)
                && (spec_val_tag(leaves@[k].1.raw) == ValTag::Ref44 ==> leaves@[k].0 < dst.words@.len())
                && (spec_val_tag(leaves@[k].3.raw) != ValTag::Ref44 ==> leaves@[k].2 == 0)
                && (spec_val_tag(leaves@[k].3.raw) == ValTag::Ref44 ==> leaves@[k].2 < dst.words@.len())
            ),
            forall |k: int| 0 <= k < branches@.len() ==> branches@[k] < dst.words@.len(),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases 16u8 - b,
    {
        let mut bucket: Vec<(u32, usize, Val64, usize, Val64)> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                n == entries@.len() && n <= 1048576,
                i <= n,
                b < 16u8,
                shift < 32u8,
                bucket@.len() <= i,
                forall |k: int| 0 <= k < bucket@.len() ==> (
                    (spec_val_tag(bucket@[k].2.raw) != ValTag::Ref44 ==> bucket@[k].1 == 0)
                    && (spec_val_tag(bucket@[k].2.raw) == ValTag::Ref44 ==> bucket@[k].1 < old(dst).words@.len())
                    && (spec_val_tag(bucket@[k].4.raw) != ValTag::Ref44 ==> bucket@[k].3 == 0)
                    && (spec_val_tag(bucket@[k].4.raw) == ValTag::Ref44 ==> bucket@[k].3 < old(dst).words@.len())
                ),
                forall |k: int| 0 <= k < entries@.len() ==> (
                    (spec_val_tag(entries@[k].2.raw) != ValTag::Ref44 ==> entries@[k].1 == 0)
                    && (spec_val_tag(entries@[k].2.raw) == ValTag::Ref44 ==> entries@[k].1 < old(dst).words@.len())
                    && (spec_val_tag(entries@[k].4.raw) != ValTag::Ref44 ==> entries@[k].3 == 0)
                    && (spec_val_tag(entries@[k].4.raw) == ValTag::Ref44 ==> entries@[k].3 < old(dst).words@.len())
                ),
            decreases n - i,
        {
            let e = entries[i];
            if hamt_nibble(e.0, shift) == b {
                bucket.push(e);
            }
            i = i + 1;
        }
        let bit: u16 = 1u16 << (b as u16);
        if bucket.len() == 1 {
            lmask = lmask | bit;
            let (_, kb, kv, vb, vv) = bucket[0];
            leaves.push((kb, kv, vb, vv));
        } else if bucket.len() >= 2 {
            if dst.len() > usize::MAX / 2 - 1024 {
                return None;
            }
            let next_shift: u8 = if shift < 28u8 { shift + 4u8 } else { 32u8 };
            let child_addr = build_canonical_hamt(dst, bucket.as_slice(), next_shift)?;
            bmask = bmask | bit;
            branches.push(child_addr);
        }
        b = b + 1u8;
    }

    let lcnt = leaves.len();
    let bcnt = branches.len();
    let words_needed = 2 + 2 * lcnt + bcnt;
    if dst.len() > usize::MAX - words_needed {
        return None;
    }
    let addr = dst.alloc_words(words_needed);
    let dst_len = dst.len();
    dst.write_word_mutable(addr, pack_header(KIND_MAP, shift, n as u64));
    let masks: u64 = (lmask as u64) | ((bmask as u64) << 16u64);
    dst.write_word_mutable(addr + 1, masks);
    let mut li: usize = 0;
    while li < lcnt
        invariant
            dst.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.freeze_watermark <= addr,
            dst_len == dst.words@.len(),
            dst_len >= old(dst).words@.len(),
            addr + 2 + 2 * lcnt + bcnt <= dst_len,
            lcnt == leaves@.len(),
            li <= lcnt,
            forall |k: int| 0 <= k < leaves@.len() ==> (
                (spec_val_tag(leaves@[k].1.raw) != ValTag::Ref44 ==> leaves@[k].0 == 0)
                && (spec_val_tag(leaves@[k].1.raw) == ValTag::Ref44 ==> leaves@[k].0 < dst_len)
                && (spec_val_tag(leaves@[k].3.raw) != ValTag::Ref44 ==> leaves@[k].2 == 0)
                && (spec_val_tag(leaves@[k].3.raw) == ValTag::Ref44 ==> leaves@[k].2 < dst_len)
            ),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases lcnt - li,
    {
        let (kb, kv, vb, vv) = leaves[li];
        let kslot = addr + 2 + 2 * li;
        let vslot = kslot + 1;
        let rk = if val_tag(kv) == ValTag::Ref44 { rebase_val64(kv, kb, kslot, dst_len, false)? } else { kv };
        let rv = if val_tag(vv) == ValTag::Ref44 { rebase_val64(vv, vb, vslot, dst_len, false)? } else { vv };
        dst.write_word_mutable(kslot, rk.raw);
        dst.write_word_mutable(vslot, rv.raw);
        li = li + 1;
    }
    let mut bi: usize = 0;
    while bi < bcnt
        invariant
            dst.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.freeze_watermark <= addr,
            dst_len == dst.words@.len(),
            dst_len >= old(dst).words@.len(),
            addr + 2 + 2 * lcnt + bcnt <= dst_len,
            bcnt == branches@.len(),
            bi <= bcnt,
            forall |k: int| 0 <= k < branches@.len() ==> branches@[k] < dst_len,
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases bcnt - bi,
    {
        let bslot = addr + 2 + 2 * lcnt + bi;
        let cref = make_rel_ref(KIND_MAP, bslot, branches[bi])?;
        dst.write_word_mutable(bslot, cref.raw);
        bi = bi + 1;
    }
    Some(addr)
}

#[cfg_attr(verus_keep_ghost, verifier::rlimit(25))]
fn build_canonical_vec(
    dst: &mut Arena,
    items: &[(usize, Val64)],
) -> (res: Option<(usize, Val64)>)
    requires
        old(dst).wf(),
        old(dst).words@.len() <= usize::MAX / 2,
        items@.len() <= 1048576,
        forall |k: int| 0 <= k < items@.len() ==> (
            spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0
        ) && (
            spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < old(dst).words@.len()
        ),
    ensures
        final(dst).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((base, v)) => {
                (spec_val_tag(v.raw) != ValTag::Ref44 ==> base == 0)
                && (spec_val_tag(v.raw) == ValTag::Ref44 ==> base < final(dst).words@.len())
            },
            None => true,
        },
{
    let n = items.len();
    if n == 0 {
        return Some((0usize, val_empty_vec()));
    }
    let mut cur_nodes: Vec<(usize, u64)> = Vec::new();
    let mut start: usize = 0;
    while start < n
        invariant
            dst.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            n == items@.len() && n >= 1 && n <= 1048576,
            start <= n,
            start > 0 ==> cur_nodes@.len() >= 1,
            forall |k: int| 0 <= k < items@.len() ==> (
                (spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0)
                && (spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < old(dst).words@.len())
            ),
            forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < dst.words@.len(),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases n - start,
    {
        let rem = n - start;
        let chunk: usize = if rem > 16 { 16 } else { rem };
        if dst.len() > usize::MAX - 1 - chunk { return None; }
        let addr = dst.alloc_words(1 + chunk);
        let dst_len = dst.len();
        dst.write_word_mutable(addr, pack_header(KIND_VEC, 0u8, chunk as u64));
        let mut k: usize = 0;
        while k < chunk
            invariant
                dst.wf(),
                dst.freeze_watermark == old(dst).freeze_watermark,
                dst.freeze_watermark <= addr,
                dst_len == dst.words@.len(),
                dst_len >= old(dst).words@.len(),
                addr + 1 + chunk <= dst_len,
                start + chunk <= n && n == items@.len(),
                k <= chunk,
                forall |m: int| 0 <= m < items@.len() ==> (
                    (spec_val_tag(items@[m].1.raw) != ValTag::Ref44 ==> items@[m].0 == 0)
                    && (spec_val_tag(items@[m].1.raw) == ValTag::Ref44 ==> items@[m].0 < dst_len)
                ),
                forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
            decreases chunk - k,
        {
            let (eb, ev) = items[start + k];
            let slot = addr + 1 + k;
            let rv = if val_tag(ev) == ValTag::Ref44 { rebase_val64(ev, eb, slot, dst_len, false)? } else { ev };
            dst.write_word_mutable(slot, rv.raw);
            k = k + 1;
        }
        cur_nodes.push((addr, chunk as u64));
        start = start + chunk;
    }

    let mut depth: u8 = 1u8;
    while cur_nodes.len() > 1
        invariant
            dst.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            cur_nodes@.len() >= 1,
            depth >= 1u8,
            forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < dst.words@.len(),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases cur_nodes@.len(),
    {
        if depth > VEC_MAX_DEPTH {
            return None;
        }
        let cn = cur_nodes.len();
        let mut next_nodes: Vec<(usize, u64)> = Vec::new();
        let mut s: usize = 0;
        while s < cn
            invariant
                dst.wf(),
                dst.freeze_watermark == old(dst).freeze_watermark,
                dst.words@.len() >= old(dst).words@.len(),
                cn == cur_nodes@.len() && cn > 1,
                s <= cn,
                s == 0 ==> next_nodes@.len() == 0,
                s > 0 ==> next_nodes@.len() >= 1,
                s < cn ==> next_nodes@.len() * 16 == s,
                s == cn ==> (next_nodes@.len() - 1) * 16 < cn,
                forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < dst.words@.len(),
                forall |k: int| 0 <= k < next_nodes@.len() ==> next_nodes@[k].0 < dst.words@.len(),
                forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
            decreases cn - s,
        {
            let rem = cn - s;
            let chunk: usize = if rem > 16 { 16 } else { rem };
            let mut total_cnt: u64 = 0u64;
            let mut c: usize = 0;
            while c < chunk
                invariant
                    dst.wf(),
                    dst.freeze_watermark == old(dst).freeze_watermark,
                    dst.words@.len() >= old(dst).words@.len(),
                    forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                    c <= chunk && s + chunk <= cn && cn == cur_nodes@.len(),
                    total_cnt <= 0x0000_FFFF_FFFF_FFFFu64,
                decreases chunk - c,
            {
                let cnt = cur_nodes[s + c].1;
                if cnt > 0x0000_FFFF_FFFF_FFFFu64 || total_cnt > 0x0000_FFFF_FFFF_FFFFu64 - cnt {
                    return None;
                }
                total_cnt = total_cnt + cnt;
                c = c + 1;
            }
            if dst.len() > usize::MAX - 1 - chunk { return None; }
            let addr = dst.alloc_words(1 + chunk);
            let dst_len = dst.len();
            dst.write_word_mutable(addr, pack_header(KIND_VEC, depth, total_cnt));
            let mut k: usize = 0;
            while k < chunk
                invariant
                    dst.wf(),
                    dst.freeze_watermark == old(dst).freeze_watermark,
                    dst.freeze_watermark <= addr,
                    dst_len == dst.words@.len(),
                    dst_len >= old(dst).words@.len(),
                    addr + 1 + chunk <= dst_len,
                    s + chunk <= cn && cn == cur_nodes@.len(),
                    k <= chunk,
                    forall |m: int| 0 <= m < cur_nodes@.len() ==> cur_nodes@[m].0 < dst_len,
                    forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
                decreases chunk - k,
            {
                let slot = addr + 1 + k;
                let cref = make_rel_ref(KIND_VEC, slot, cur_nodes[s + k].0)?;
                dst.write_word_mutable(slot, cref.raw);
                k = k + 1;
            }
            next_nodes.push((addr, total_cnt));
            s = s + chunk;
        }
        assert(next_nodes@.len() < cn) by (nonlinear_arith)
            requires cn > 1, next_nodes@.len() >= 1, (next_nodes@.len() - 1) * 16 < cn;
        cur_nodes = next_nodes;
        depth = depth + 1u8;
    }
    let root_addr = cur_nodes[0].0;
    let r = make_rel_ref(KIND_VEC, root_addr, root_addr)?;
    Some((root_addr, r))
}

fn build_canonical_record(
    dst: &mut Arena,
    dst_shapes: &mut ShapeCache,
    fields: &[(u32, usize, Val64)],
) -> (res: Option<(usize, Val64)>)
    requires
        old(dst).wf(),
        old(dst_shapes).wf(),
        old(dst).words@.len() <= usize::MAX / 2,
        fields@.len() <= 65535,
        forall |k: int| 0 <= k < fields@.len() ==> (
            spec_val_tag(fields@[k].2.raw) != ValTag::Ref44 ==> fields@[k].1 == 0
        ) && (
            spec_val_tag(fields@[k].2.raw) == ValTag::Ref44 ==> fields@[k].1 < old(dst).words@.len()
        ),
    ensures
        final(dst).wf(),
        final(dst_shapes).wf(),
        final(dst).freeze_watermark == old(dst).freeze_watermark,
        final(dst).words@.len() >= old(dst).words@.len(),
        forall |i: int| 0 <= i < old(dst).freeze_watermark ==> final(dst).words@[i] == old(dst).words@[i],
        match res {
            Some((base, v)) => {
                (spec_val_tag(v.raw) != ValTag::Ref44 ==> base == 0)
                && (spec_val_tag(v.raw) == ValTag::Ref44 ==> base < final(dst).words@.len())
            },
            None => true,
        },
{
    let n = fields.len();
    let mut sid_val_pairs: Vec<(u32, Val64)> = Vec::with_capacity(n);
    let mut sid_base_pairs: Vec<(u32, usize)> = Vec::with_capacity(n);
    // Rebase each field's Val64 onto its upcoming record slot!
    // First sort (sid, orig_idx) so shape sids are strictly sorted.
    let mut sort_buf: Vec<(u32, Val64)> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            dst_shapes.wf(),
            i <= n && n == fields@.len(),
            sort_buf@.len() == i,
        decreases n - i,
    {
        sort_buf.push((fields[i].0, Val64 { raw: i as u64 }));
        i = i + 1;
    }
    sort_shape_fields(&mut sort_buf);

    let mut sids: Vec<u32> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            dst.wf(),
            dst_shapes.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.words@.len() >= old(dst).words@.len(),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
            n == fields@.len(),
            j <= n && n == sort_buf@.len(),
            sids@.len() == j,
            forall |a: int, b: int| 0 <= a < b < j ==> sids@[a] < sids@[b],
            forall |m: int| 0 <= m < fields@.len() ==> (
                spec_val_tag(fields@[m].2.raw) != ValTag::Ref44 ==> fields@[m].1 == 0
            ) && (
                spec_val_tag(fields@[m].2.raw) == ValTag::Ref44 ==> fields@[m].1 < dst.words@.len()
            ),
        decreases n - j,
    {
        let sid = sort_buf[j].0;
        if j > 0 && sid <= sids[j - 1] {
            return None; // duplicate symbol ID invalid in record shape
        }
        sids.push(sid);
        j = j + 1;
    }

    if dst.len() > usize::MAX - 2 - n { return None; }
    let shape_addr = get_or_alloc_shape(dst, dst_shapes, sids.as_slice());
    if dst.len() > usize::MAX - 2 - n { return None; }
    let rec_addr = dst.alloc_words(2 + n);
    let dst_len = dst.len();
    let sref = make_rel_ref(KIND_SHAPE, rec_addr + 1, shape_addr)?;
    dst.write_word_mutable(rec_addr, pack_header(KIND_RECORD, 0u8, n as u64));
    dst.write_word_mutable(rec_addr + 1, sref.raw);

    let mut k: usize = 0;
    while k < n
        invariant
            dst.wf(),
            dst_shapes.wf(),
            dst.freeze_watermark == old(dst).freeze_watermark,
            dst.freeze_watermark <= rec_addr,
            dst_len == dst.words@.len(),
            dst_len >= old(dst).words@.len(),
            rec_addr + 2 + n <= dst_len,
            n == fields@.len(),
            n == sort_buf@.len(),
            k <= n,
            forall |m: int| 0 <= m < fields@.len() ==> (
                spec_val_tag(fields@[m].2.raw) != ValTag::Ref44 ==> fields@[m].1 == 0
            ) && (
                spec_val_tag(fields@[m].2.raw) == ValTag::Ref44 ==> fields@[m].1 < dst_len
            ),
            forall |z: int| 0 <= z < old(dst).freeze_watermark ==> dst.words@[z] == old(dst).words@[z],
        decreases n - k,
    {
        let orig_idx_u64 = sort_buf[k].1.raw;
        if orig_idx_u64 >= n as u64 { return None; }
        let orig_idx = orig_idx_u64 as usize;
        let (_, fb, fv) = fields[orig_idx];
        let rv = if val_tag(fv) == ValTag::Ref44 {
            rebase_val64(fv, fb, rec_addr + 2 + k, dst_len, false)?
        } else { fv };
        dst.write_word_mutable(rec_addr + 2 + k, rv.raw);
        k = k + 1;
    }
    let r = make_rel_ref(KIND_RECORD, rec_addr, rec_addr)?;
    let _ = sid_val_pairs;
    let _ = sid_base_pairs;
    Some((rec_addr, r))
}

// ============================================================================
// Anti-DAG-Bomb & Strictly-Backward Wire Validator
// ============================================================================
//
// Validates every node in a wire Arena `[0 .. total_words)` where `root_slot = total_words - 1`
// holds the root `Val64`:
// 1. Every `Ref44` MUST point strictly backward (`target < slot_idx` AND `target < node_addr`)!
//    This mathematically guarantees **acyclicity** without any cycle-detection stack.
// 2. Computes bottom-up saturating `expanded_nodes[addr]` and `depth[addr]` in a single linear pass.
// 3. Rejects DAG bombs when `expanded_nodes > budget.max_expanded_nodes` or `depth > budget.max_depth`!

fn sat_add(a: u64, b: u64) -> (s: u64)
    ensures s >= a && s >= b,
{
    if a > u64::MAX - b { u64::MAX } else { a + b }
}

fn validate_wire_child_ref(
    words: &[u64],
    slot_idx: usize,
    cur_node_addr: usize,
    node_start_map: &[bool],
    node_weight: &[u64],
    node_depth: &[u32],
    acc_weight: &mut u64,
    acc_depth: &mut u32,
    budget: WireBudget,
) -> Result<(), WireError>
    requires
        words@.len() == node_start_map@.len(),
        words@.len() == node_weight@.len(),
        words@.len() == node_depth@.len(),
        cur_node_addr <= slot_idx && slot_idx < words@.len(),
{
    let w = Val64 { raw: words[slot_idx] };
    match val_tag(w) {
        ValTag::Invalid | ValTag::Tombstone => return Err(WireError::MalformedNode),
        ValTag::Ref44 => {
            let (kind, rel) = decode_ref44(w);
            let target = match resolve_rel_addr(slot_idx, rel, words.len(), true) {
                Some(t) => t,
                None => return Err(WireError::ForwardOrCyclicRef),
            };
            if target >= cur_node_addr {
                return Err(WireError::ForwardOrCyclicRef);
            }
            if !node_start_map[target] {
                return Err(WireError::OutOfBounds);
            }
            let thdr = words[target];
            if header_kind(thdr) != kind {
                return Err(WireError::KindMismatch);
            }
            *acc_weight = sat_add(*acc_weight, node_weight[target]);
            if *acc_weight > budget.max_expanded_nodes {
                return Err(WireError::DagBombRejected);
            }
            let cd = node_depth[target];
            if cd >= budget.max_depth {
                return Err(WireError::DepthExceeded);
            }
            let next_d = cd + 1;
            if next_d > *acc_depth {
                *acc_depth = next_d;
            }
            Ok(())
        },
        _ => {
            *acc_weight = sat_add(*acc_weight, 1u64);
            if *acc_weight > budget.max_expanded_nodes {
                return Err(WireError::DagBombRejected);
            }
            Ok(())
        },
    }
}

pub fn validate_wire_dag(
    words: &[u64],
    budget: WireBudget,
) -> Result<WireStats, WireError> {
    let total = words.len();
    if total == 0 || total > budget.max_arena_words {
        return Err(WireError::OutOfBounds);
    }
    let root_slot = total - 1;
    let mut node_start_map: Vec<bool> = Vec::with_capacity(total);
    let mut node_weight: Vec<u64> = Vec::with_capacity(total);
    let mut node_depth: Vec<u32> = Vec::with_capacity(total);
    let mut z: usize = 0;
    while z < total
        invariant
            z <= total,
            node_start_map@.len() == z,
            node_weight@.len() == z,
            node_depth@.len() == z,
        decreases total - z,
    {
        node_start_map.push(false);
        node_weight.push(0u64);
        node_depth.push(0u32);
        z = z + 1;
    }

    let mut pos: usize = 0;
    let mut node_count: usize = 0;
    while pos < root_slot
        invariant
            pos <= root_slot && root_slot < total,
            node_count <= pos,
            total == words@.len(),
            node_start_map@.len() == total,
            node_weight@.len() == total,
            node_depth@.len() == total,
        decreases root_slot - pos,
    {
        let hdr = words[pos];
        let kind = header_kind(hdr);
        if kind > KIND_MAX {
            return Err(WireError::MalformedNode);
        }
        let mut w_len: usize = 0;
        let mut cur_weight: u64 = 1u64;
        let mut cur_depth: u32 = 1u32;

        if kind == KIND_I64 || kind == KIND_U64 {
            w_len = 2;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
        } else if kind == KIND_DEC128 {
            w_len = 3;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
        } else if kind == KIND_BIGINT {
            let l_u64 = header_len(hdr);
            if l_u64 > 4096u64 { return Err(WireError::OutOfBounds); }
            w_len = 1 + (l_u64 as usize);
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
        } else if kind == KIND_STR || kind == KIND_BIN {
            let bl_u64 = header_len(hdr);
            if bl_u64 > 16777216u64 { return Err(WireError::OutOfBounds); }
            let wc = words_for_bytes(bl_u64 as usize);
            w_len = 1 + wc;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
        } else if kind == KIND_SHAPE {
            let fc_u64 = header_len(hdr);
            if fc_u64 > 65535u64 { return Err(WireError::OutOfBounds); }
            w_len = 2 + (fc_u64 as usize);
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
        } else if kind == KIND_RECORD {
            let fc_u64 = header_len(hdr);
            if fc_u64 > 65535u64 { return Err(WireError::OutOfBounds); }
            let fc = fc_u64 as usize;
            w_len = 2 + fc;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            // Check shape ref at pos + 1
            validate_wire_child_ref(
                words, pos + 1, pos,
                node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                &mut cur_weight, &mut cur_depth, budget,
            )?;
            let mut i: usize = 0;
            while i < fc
                invariant
                    i <= fc,
                    pos + 2 + fc <= root_slot && root_slot < total,
                    total == words@.len(),
                    node_start_map@.len() == total,
                    node_weight@.len() == total,
                    node_depth@.len() == total,
                decreases fc - i,
            {
                validate_wire_child_ref(
                    words, pos + 2 + i, pos,
                    node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                    &mut cur_weight, &mut cur_depth, budget,
                )?;
                i = i + 1;
            }
        } else if kind == KIND_VEC {
            let depth = header_flags(hdr);
            let tlen = header_len(hdr);
            if depth > VEC_MAX_DEPTH || tlen == 0 { return Err(WireError::MalformedNode); }
            let stride = pow16(depth);
            if tlen > 16u64 * stride { return Err(WireError::MalformedNode); }
            let nslots_u64 = (tlen - 1) / stride + 1;
            if nslots_u64 > 16u64 { return Err(WireError::MalformedNode); }
            let nslots = nslots_u64 as usize;
            w_len = 1 + nslots;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            let mut i: usize = 0;
            while i < nslots
                invariant
                    i <= nslots,
                    pos + 1 + nslots <= root_slot && root_slot < total,
                    total == words@.len(),
                    node_start_map@.len() == total,
                    node_weight@.len() == total,
                    node_depth@.len() == total,
                decreases nslots - i,
            {
                validate_wire_child_ref(
                    words, pos + 1 + i, pos,
                    node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                    &mut cur_weight, &mut cur_depth, budget,
                )?;
                i = i + 1;
            }
        } else if kind == KIND_MAP {
            let shift = header_flags(hdr);
            if shift > 32 { return Err(WireError::MalformedNode); }
            let mut lcnt: usize = 0;
            let mut bcnt: usize = 0;
            if shift == 32 {
                let c_u64 = header_len(hdr);
                if c_u64 > 16u64 { return Err(WireError::MalformedNode); }
                lcnt = c_u64 as usize;
                w_len = 2 + 2 * lcnt;
            } else {
                if 2 > root_slot - pos { return Err(WireError::OutOfBounds); }
                let masks = words[pos + 1];
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let lmask = (masks & 0xFFFFu64) as u16;
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let bmask = ((masks >> 16u64) & 0xFFFFu64) as u16;
                if (lmask & bmask) != 0u16 { return Err(WireError::MalformedNode); }
                lcnt = popcount16_verified(lmask);
                bcnt = popcount16_verified(bmask);
                w_len = 2 + 2 * lcnt + bcnt;
            }
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            let slots = 2 * lcnt + bcnt;
            let mut i: usize = 0;
            while i < slots
                invariant
                    i <= slots,
                    pos + 2 + slots <= root_slot && root_slot < total,
                    total == words@.len(),
                    node_start_map@.len() == total,
                    node_weight@.len() == total,
                    node_depth@.len() == total,
                decreases slots - i,
            {
                validate_wire_child_ref(
                    words, pos + 2 + i, pos,
                    node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                    &mut cur_weight, &mut cur_depth, budget,
                )?;
                i = i + 1;
            }
        } else if kind == KIND_SET {
            let cnt_u64 = header_len(hdr);
            if cnt_u64 > 65535u64 { return Err(WireError::OutOfBounds); }
            let cnt = cnt_u64 as usize;
            w_len = 1 + cnt;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            let mut i: usize = 0;
            while i < cnt
                invariant
                    i <= cnt,
                    pos + 1 + cnt <= root_slot && root_slot < total,
                    total == words@.len(),
                    node_start_map@.len() == total,
                    node_weight@.len() == total,
                    node_depth@.len() == total,
                decreases cnt - i,
            {
                validate_wire_child_ref(
                    words, pos + 1 + i, pos,
                    node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                    &mut cur_weight, &mut cur_depth, budget,
                )?;
                i = i + 1;
            }
        } else if kind == KIND_VARIANT {
            w_len = 2;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            validate_wire_child_ref(
                words, pos + 1, pos,
                node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                &mut cur_weight, &mut cur_depth, budget,
            )?;
        } else if kind == KIND_ORDERED_MAP {
            let cnt_u64 = header_len(hdr);
            if cnt_u64 > 65535u64 { return Err(WireError::OutOfBounds); }
            let cnt = cnt_u64 as usize;
            w_len = 1 + 2 * cnt;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            let mut i: usize = 0;
            while i < 2 * cnt
                invariant
                    i <= 2 * cnt,
                    pos + 1 + 2 * cnt <= root_slot && root_slot < total,
                    total == words@.len(),
                    node_start_map@.len() == total,
                    node_weight@.len() == total,
                    node_depth@.len() == total,
                decreases 2 * cnt - i,
            {
                validate_wire_child_ref(
                    words, pos + 1 + i, pos,
                    node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                    &mut cur_weight, &mut cur_depth, budget,
                )?;
                i = i + 1;
            }
        } else if kind == KIND_SLICE_VIEW {
            w_len = 3;
            if w_len > root_slot - pos { return Err(WireError::OutOfBounds); }
            validate_wire_child_ref(
                words, pos + 1, pos,
                node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
                &mut cur_weight, &mut cur_depth, budget,
            )?;
        } else {
            return Err(WireError::MalformedNode);
        }

        if cur_weight > budget.max_expanded_nodes {
            return Err(WireError::DagBombRejected);
        }
        if cur_depth > budget.max_depth {
            return Err(WireError::DepthExceeded);
        }
        node_start_map.set(pos, true);
        node_weight.set(pos, cur_weight);
        node_depth.set(pos, cur_depth);
        node_count = node_count + 1;
        pos = pos + w_len;
    }

    // Validate final root trailer word at `root_slot`
    let mut root_weight: u64 = 0u64;
    let mut root_depth: u32 = 1u32;
    validate_wire_child_ref(
        words, root_slot, root_slot,
        node_start_map.as_slice(), node_weight.as_slice(), node_depth.as_slice(),
        &mut root_weight, &mut root_depth, budget,
    )?;
    Ok(WireStats {
        node_count,
        expanded_nodes: root_weight,
        max_depth: root_depth,
    })
}

#[verifier::external_body]
fn push_bytes_slice(out: &mut Vec<u8>, bytes: &[u8])
    requires old(out)@.len() <= usize::MAX - bytes@.len(),
    ensures final(out)@.len() == old(out)@.len() + bytes@.len(),
{
    out.extend_from_slice(bytes);
}

#[verifier::external_body]
fn push_words_le_bulk(out: &mut Vec<u8>, words: &[u64])
    requires
        words@.len() <= usize::MAX / 8,
        old(out)@.len() <= usize::MAX - words@.len() * 8,
    ensures
        final(out)@.len() == old(out)@.len() + words@.len() * 8,
{
    #[cfg(target_endian = "little")]
    {
        if !words.is_empty() {
            let raw = unsafe {
                core::slice::from_raw_parts(words.as_ptr() as *const u8, words.len() * 8)
            };
            out.extend_from_slice(raw);
        }
        return;
    }
    #[cfg(not(target_endian = "little"))]
    {
        for &w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
    }
}

#[verifier::external_body]
fn decode_words_le_bulk(bytes: &[u8], pos: usize, word_cnt: usize, words: &mut Vec<u64>)
    requires
        word_cnt <= usize::MAX / 8,
        pos <= bytes@.len(),
        bytes@.len() - pos >= word_cnt * 8,
        old(words)@.len() <= usize::MAX - word_cnt,
    ensures
        final(words)@.len() == old(words)@.len() + word_cnt,
{
    #[cfg(target_endian = "little")]
    {
        if word_cnt > 0 {
            let start = words.len();
            words.resize(start + word_cnt, 0u64);
            let src = &bytes[pos..pos + word_cnt * 8];
            unsafe {
                core::ptr::copy_nonoverlapping(
                    src.as_ptr(),
                    words.as_mut_ptr().add(start) as *mut u8,
                    word_cnt * 8,
                );
            }
        }
        return;
    }
    #[cfg(not(target_endian = "little"))]
    {
        let mut i = 0;
        while i < word_cnt {
            let off = pos + i * 8;
            let mut arr = [0u8; 8];
            arr.copy_from_slice(&bytes[off..off + 8]);
            words.push(u64::from_le_bytes(arr));
            i += 1;
        }
    }
}

#[verifier::external_body]
fn intern_slice_range(syms: &mut SymbolTable, bytes: &[u8], pos: usize, slen: usize) -> Option<u32>
    requires
        old(syms).wf(),
        pos <= bytes@.len(),
        bytes@.len() - pos >= slen,
    ensures
        final(syms).wf(),
{
    syms.intern(&bytes[pos..pos + slen])
}

/// Export canonical wire bytes (`STRATA01`) from `(arena, syms, root_slot, root_val)`
/// with configurable `WireIntegrityMode`:
/// - `FullMerkleAndMac`: canonical clone + per-node BLAKE3 Merkle root + whole-frame BLAKE3 MAC.
/// - `MacOnly`: canonical clone + whole-frame BLAKE3 MAC (Merkle slot zeroed).
/// - `NoHash`: canonical clone only (64B integrity trailer zeroed; zero cryptographic hashing).
pub fn export_wire_with_mode(
    src: &Arena,
    src_syms: &SymbolTable,
    root_slot: usize,
    root_val: Val64,
    mode: WireIntegrityMode,
) -> Option<Vec<u8>>
    requires
        src.wf(),
        src_syms.wf(),
{
    let mut dst = Arena::new();
    let mut dst_syms = SymbolTable::new();
    let mut dst_shapes = ShapeCache::new();
    let (rb, rv) = canonical_clone_val(src, src_syms, &mut dst, &mut dst_syms, &mut dst_shapes, root_slot, root_val, 0)?;
    if dst.len() >= usize::MAX { return None; }
    let trailer_slot = dst.alloc_words(1);
    let dst_len = dst.len();
    let trailer_val = if val_tag(rv) == ValTag::Ref44 {
        rebase_val64(rv, rb, trailer_slot, dst_len, true)?
    } else { rv };
    dst.write_word_mutable(trailer_slot, trailer_val.raw);
    dst.freeze();

    let mroot: Digest32 = match mode {
        WireIntegrityMode::FullMerkleAndMac => {
            let mut cache = MerkleCache::new();
            merkle_hash_val(&dst, &dst_syms, trailer_slot, trailer_val, &mut cache, 0)?
        },
        WireIntegrityMode::MacOnly | WireIntegrityMode::NoHash => [0u8; 32],
    };

    let word_cnt = dst.len();
    let sym_cnt_usize = dst_syms.symbols.len();
    let mut sym_bytes_total: usize = 0;
    let mut sb: usize = 0;
    while sb < sym_cnt_usize
        invariant
            dst_syms.wf(),
            sb <= sym_cnt_usize && sym_cnt_usize == dst_syms.symbols@.len(),
        decreases sym_cnt_usize - sb,
    {
        let slen = dst_syms.symbols[sb].len();
        if slen > 0xFFFF_FFFFusize || slen > usize::MAX - 4 || sym_bytes_total > usize::MAX - 4 - slen {
            return None;
        }
        sym_bytes_total = sym_bytes_total + 4 + slen;
        sb = sb + 1;
    }
    if word_cnt > usize::MAX / 8 - 16 { return None; }
    let words_bytes = word_cnt * 8;
    let fixed_overhead: usize = 8 + 4 + 8 + 64;
    if sym_bytes_total > usize::MAX - fixed_overhead - words_bytes {
        return None;
    }
    let total_cap = fixed_overhead + sym_bytes_total + words_bytes;
    let mut out: Vec<u8> = Vec::with_capacity(total_cap);

    let mut m: usize = 0;
    while m < 8
        invariant m <= 8 && out@.len() == m,
        decreases 8 - m,
    {
        out.push(WIRE_MAGIC[m]);
        m = m + 1;
    }
    let sym_cnt = sym_cnt_usize as u32;
    push_u32_le(&mut out, sym_cnt);
    let mut s: usize = 0;
    while s < dst_syms.symbols.len()
        invariant
            dst.wf(),
            dst_syms.wf(),
            s <= dst_syms.symbols@.len(),
        decreases dst_syms.symbols@.len() - s,
    {
        let sym = dst_syms.symbols[s].as_slice();
        if sym.len() > 0xFFFF_FFFFusize || out.len() > usize::MAX - 4 || out.len() + 4 > usize::MAX - sym.len() {
            return None;
        }
        push_u32_le(&mut out, sym.len() as u32);
        push_bytes_slice(&mut out, sym);
        s = s + 1;
    }

    if word_cnt > usize::MAX / 8 || out.len() > usize::MAX - 72 || word_cnt * 8 > usize::MAX - out.len() - 72 {
        return None;
    }
    push_u64_wire(&mut out, word_cnt as u64);
    push_words_le_bulk(&mut out, dst.words.as_slice());

    // Merkle root (32B, or zeroed if skipped)
    push_bytes_slice(&mut out, &mroot);

    // Whole-frame BLAKE3 integrity digest (32B, or zeroed if NoHash)
    if out.len() >= usize::MAX { return None; }
    let frame_hash: Digest32 = match mode {
        WireIntegrityMode::FullMerkleAndMac | WireIntegrityMode::MacOnly => {
            fast_blake3_hash(out.as_slice())
        },
        WireIntegrityMode::NoHash => [0u8; 32],
    };
    if out.len() > usize::MAX - 32 { return None; }
    push_bytes_slice(&mut out, &frame_hash);
    Some(out)
}

/// Export canonical wire bytes (`STRATA01`) with full BLAKE3 Merkle root and whole-frame MAC.
pub fn export_wire(
    src: &Arena,
    src_syms: &SymbolTable,
    root_slot: usize,
    root_val: Val64,
) -> Option<Vec<u8>>
    requires
        src.wf(),
        src_syms.wf(),
{
    export_wire_with_mode(src, src_syms, root_slot, root_val, WireIntegrityMode::FullMerkleAndMac)
}

/// Export canonical wire bytes (`STRATA01`) with whole-frame BLAKE3 MAC only (skips per-node Merkle hashing).
pub fn export_wire_mac_only(
    src: &Arena,
    src_syms: &SymbolTable,
    root_slot: usize,
    root_val: Val64,
) -> Option<Vec<u8>>
    requires
        src.wf(),
        src_syms.wf(),
{
    export_wire_with_mode(src, src_syms, root_slot, root_val, WireIntegrityMode::MacOnly)
}

/// Export canonical wire bytes (`STRATA01`) with no cryptographic hashing (skips both Merkle root and frame MAC).
pub fn export_wire_no_hash(
    src: &Arena,
    src_syms: &SymbolTable,
    root_slot: usize,
    root_val: Val64,
) -> Option<Vec<u8>>
    requires
        src.wf(),
        src_syms.wf(),
{
    export_wire_with_mode(src, src_syms, root_slot, root_val, WireIntegrityMode::NoHash)
}

pub fn decode_wire_with_mode(
    bytes: &[u8],
    budget: WireBudget,
    mode: WireIntegrityMode,
) -> Result<(Arena, SymbolTable, usize, Val64, Digest32, WireStats), WireError> {
    if bytes.len() < 8 + 4 + 8 + 64 {
        return Err(WireError::Truncated);
    }
    let mut m: usize = 0;
    while m < 8
        invariant m <= 8 && bytes@.len() >= 84,
        decreases 8 - m,
    {
        if bytes[m] != WIRE_MAGIC[m] {
            return Err(WireError::BadMagic);
        }
        m = m + 1;
    }

    let payload_end = bytes.len() - 32;
    let verify_mac = match mode {
        WireIntegrityMode::FullMerkleAndMac | WireIntegrityMode::MacOnly => true,
        WireIntegrityMode::NoHash => false,
    };
    let verify_merkle = match mode {
        WireIntegrityMode::FullMerkleAndMac => true,
        WireIntegrityMode::MacOnly | WireIntegrityMode::NoHash => false,
    };

    if verify_mac {
        // Verify whole-frame BLAKE3 integrity digest (zero-copy prefix slice!)
        let expected_mac = fast_blake3_hash_prefix(bytes, payload_end);
        let mut mi: usize = 0;
        while mi < 32
            invariant
                mi <= 32,
                payload_end + 32 == bytes@.len(),
                bytes@.len() <= usize::MAX,
            decreases 32 - mi,
        {
            if bytes[payload_end + mi] != expected_mac[mi] {
                return Err(WireError::IntegrityMismatch);
            }
            mi = mi + 1;
        }
    }

    let mut pos: usize = 8;
    if payload_end - pos < 4 { return Err(WireError::Truncated); }
    let sym_cnt = read_u32_wire(bytes, pos) as usize;
    pos = pos + 4;

    let mut syms = SymbolTable::new();
    let mut si: usize = 0;
    while si < sym_cnt
        invariant
            syms.wf(),
            si <= sym_cnt,
            pos <= payload_end && payload_end <= bytes@.len(),
        decreases sym_cnt - si,
    {
        if payload_end - pos < 4 { return Err(WireError::Truncated); }
        let slen = read_u32_wire(bytes, pos) as usize;
        pos = pos + 4;
        if payload_end - pos < slen { return Err(WireError::Truncated); }
        if intern_slice_range(&mut syms, bytes, pos, slen).is_none() {
            return Err(WireError::MalformedNode);
        }
        pos = pos + slen;
        si = si + 1;
    }

    if payload_end - pos < 8 { return Err(WireError::Truncated); }
    let word_cnt_u64 = read_u64_wire(bytes, pos);
    pos = pos + 8;
    if word_cnt_u64 == 0 || word_cnt_u64 > budget.max_arena_words as u64 {
        return Err(WireError::OutOfBounds);
    }
    let word_cnt = word_cnt_u64 as usize;
    if word_cnt > usize::MAX / 8 - 16 || word_cnt > (payload_end - pos) / 8 {
        return Err(WireError::Truncated);
    }
    let mut words: Vec<u64> = Vec::with_capacity(word_cnt);
    decode_words_le_bulk(bytes, pos, word_cnt, &mut words);
    pos = pos + word_cnt * 8;
    if payload_end - pos != 32 {
        return Err(WireError::Truncated);
    }
    let mut expected_merkle: [u8; 32] = [0u8; 32];
    let mut di: usize = 0;
    while di < 32
        invariant di <= 32 && pos + 32 == payload_end && payload_end <= bytes@.len(),
        decreases 32 - di,
    {
        expected_merkle[di] = bytes[pos + di];
        di = di + 1;
    }

    let stats = validate_wire_dag(words.as_slice(), budget)?;

    let arena = Arena::from_frozen_words(words);
    let root_slot = word_cnt - 1;
    let root_val = Val64 { raw: arena.read_word(root_slot) };

    if !verify_merkle {
        return Ok((arena, syms, root_slot, root_val, expected_merkle, stats));
    }

    let mut cache = MerkleCache::new();
    let actual_merkle = match merkle_hash_val(&arena, &syms, root_slot, root_val, &mut cache, 0) {
        Some(d) => d,
        None => return Err(WireError::MalformedNode),
    };
    let mut eq_i: usize = 0;
    while eq_i < 32
        invariant eq_i <= 32,
        decreases 32 - eq_i,
    {
        if actual_merkle[eq_i] != expected_merkle[eq_i] {
            return Err(WireError::MerkleMismatch);
        }
        eq_i = eq_i + 1;
    }
    Ok((arena, syms, root_slot, root_val, actual_merkle, stats))
}

/// Decode and fully verify a wire frame (`STRATA01`):
/// Checks Magic, BLAKE3 whole-frame integrity, symbol table, strictly-backward DAG & Anti-DAG-Bomb budget,
/// and canonical BLAKE3 Merkle root!
pub fn decode_wire_checked(
    bytes: &[u8],
    budget: WireBudget,
) -> Result<(Arena, SymbolTable, usize, Val64, Digest32, WireStats), WireError> {
    decode_wire_with_mode(bytes, budget, WireIntegrityMode::FullMerkleAndMac)
}

/// Fast wire decoder: verifies Magic, whole-frame BLAKE3 MAC, SymbolTable, and full Anti-DAG-Bomb
/// structural validation (`validate_wire_dag`), while trusting the MAC-protected Merkle root header
/// instead of re-hashing every node on trusted IPC / storage reads.
pub fn decode_wire_mac_only(
    bytes: &[u8],
    budget: WireBudget,
) -> Result<(Arena, SymbolTable, usize, Val64, Digest32, WireStats), WireError> {
    decode_wire_with_mode(bytes, budget, WireIntegrityMode::MacOnly)
}

/// Zero-hash wire decoder: skips all BLAKE3 hashing while still enforcing Magic, bounds,
/// SymbolTable uniqueness, and full O(N) Anti-DAG-Bomb structural validation (`validate_wire_dag`).
pub fn decode_wire_no_hash(
    bytes: &[u8],
    budget: WireBudget,
) -> Result<(Arena, SymbolTable, usize, Val64, Digest32, WireStats), WireError> {
    decode_wire_with_mode(bytes, budget, WireIntegrityMode::NoHash)
}

/// Vacuum (and optionally cryptographically wipe) an Arena + SymbolTable into a fresh compact frozen Arena.
pub fn vacuum_arena(
    src: &mut Arena,
    src_syms: &SymbolTable,
    root_slot: usize,
    root_val: Val64,
    secure_scrub_src: bool,
) -> (res: Option<(Arena, SymbolTable, ShapeCache, usize, Val64)>)
    requires
        old(src).wf(),
        src_syms.wf(),
    ensures
        final(src).wf(),
        secure_scrub_src ==> forall |i: int| 0 <= i < final(src).words@.len() ==> final(src).words@[i] == 0u64,
        match res {
            Some((a, s, sh, slot, _)) => a.wf() && s.wf() && sh.wf() && slot < a.words@.len() && a.freeze_watermark == a.words@.len(),
            None => true,
        },
{
    let mut dst = Arena::new();
    let mut dst_syms = SymbolTable::new();
    let mut dst_shapes = ShapeCache::new();
    let cloned = canonical_clone_val(src, src_syms, &mut dst, &mut dst_syms, &mut dst_shapes, root_slot, root_val, 0);
    if secure_scrub_src {
        src.secure_scrub_all();
    }
    let (rb, rv) = cloned?;
    if dst.len() >= usize::MAX { return None; }
    let trailer_slot = dst.alloc_words(1);
    let dst_len = dst.len();
    let trailer_val = if val_tag(rv) == ValTag::Ref44 {
        rebase_val64(rv, rb, trailer_slot, dst_len, true)?
    } else { rv };
    dst.write_word_mutable(trailer_slot, trailer_val.raw);
    dst.freeze();
    Some((dst, dst_syms, dst_shapes, trailer_slot, trailer_val))
}

} // verus!
