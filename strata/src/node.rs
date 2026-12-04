use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;

verus! {

// ============================================================================
// Node Headers, Relative 44-bit Addressing, and Canonical Tag Layout
// ============================================================================
//
// Every heap node in the Arena starts with a 64-bit header word:
//   [63:56] = kind: u8 (0..15, matching Val64 Ref44 KindHint)
//   [55:48] = flags: u8 (subkind, shift/depth, sign, etc.)
//   [47:0]  = len: u64 (byte count, element count, field count, limb count, etc.)

pub open spec fn spec_pack_header(kind: u8, flags: u8, len: u64) -> u64 {
    ((kind as u64) << 56u64) | ((flags as u64) << 48u64) | (len & 0x0000_FFFF_FFFF_FFFFu64)
}

pub open spec fn spec_header_kind(h: u64) -> u8 {
    ((h >> 56u64) & 0xFFu64) as u8
}

pub open spec fn spec_header_flags(h: u64) -> u8 {
    ((h >> 48u64) & 0xFFu64) as u8
}

pub open spec fn spec_header_len(h: u64) -> u64 {
    h & 0x0000_FFFF_FFFF_FFFFu64
}

pub fn pack_header(kind: u8, flags: u8, len: u64) -> (h: u64)
    requires
        kind <= KIND_MAX,
        len <= 0x0000_FFFF_FFFF_FFFFu64,
    ensures
        h == spec_pack_header(kind, flags, len),
        spec_header_kind(h) == kind,
        spec_header_flags(h) == flags,
        spec_header_len(h) == len,
{
    let h = ((kind as u64) << 56u64) | ((flags as u64) << 48u64) | (len & 0x0000_FFFF_FFFF_FFFFu64);
    assert(
        spec_header_kind(h) == kind
        && spec_header_flags(h) == flags
        && spec_header_len(h) == len
    ) by (bit_vector)
        requires
            kind <= 15u8,
            len <= 0x0000_FFFF_FFFF_FFFFu64,
            h == (((kind as u64) << 56u64) | ((flags as u64) << 48u64) | (len & 0x0000_FFFF_FFFF_FFFFu64));
    h
}

pub fn header_kind(h: u64) -> (k: u8)
    ensures k == spec_header_kind(h),
{
    ((h >> 56u64) & 0xFFu64) as u8
}

pub fn header_flags(h: u64) -> (f: u8)
    ensures f == spec_header_flags(h),
{
    ((h >> 48u64) & 0xFFu64) as u8
}

pub fn header_len(h: u64) -> (l: u64)
    ensures l == spec_header_len(h),
{
    h & 0x0000_FFFF_FFFF_FFFFu64
}

// ---- Relative 44-bit word pointer resolution & construction ----

pub open spec fn spec_rel_target(base_word_idx: nat, rel_words: int) -> int {
    (base_word_idx as int) + rel_words
}

pub fn resolve_rel_addr(
    base_word_idx: usize,
    rel_words: i64,
    arena_len: usize,
    require_backward: bool,
) -> (res: Option<usize>)
    requires
        base_word_idx < arena_len,
    ensures
        match res {
            Some(target) => {
                target < arena_len
                && (target as int) == spec_rel_target(base_word_idx as nat, rel_words as int)
                && (require_backward ==> target < base_word_idx)
            },
            None => {
                let t = spec_rel_target(base_word_idx as nat, rel_words as int);
                t < 0 || t >= (arena_len as int) || (require_backward && t >= (base_word_idx as int))
            },
        },
{
    if require_backward && rel_words >= 0 {
        return None;
    }
    let target_i128: i128 = (base_word_idx as i128) + (rel_words as i128);
    if target_i128 < 0 || target_i128 >= (arena_len as i128) {
        None
    } else {
        Some(target_i128 as usize)
    }
}

pub fn make_rel_ref(kind: u8, from_word_idx: usize, target_word_idx: usize) -> (res: Option<Val64>)
    requires
        kind <= KIND_MAX,
    ensures
        match res {
            Some(v) => {
                spec_val_tag(v.raw) == ValTag::Ref44
                && spec_is_canonical_val64(v.raw)
                && spec_decode_ref44_kind(v.raw) == kind
                && spec_rel_target(from_word_idx as nat, spec_decode_ref44_rel(v.raw) as int) == (target_word_idx as int)
            },
            None => {
                let diff = (target_word_idx as int) - (from_word_idx as int);
                diff < (REL44_MIN as int) || diff > (REL44_MAX as int)
            },
        },
{
    let diff: i128 = (target_word_idx as i128) - (from_word_idx as i128);
    if diff < (REL44_MIN as i128) || diff > (REL44_MAX as i128) {
        None
    } else {
        let rel = diff as i64;
        let v = encode_ref44(kind, rel);
        Some(v)
    }
}

// ---- Word-packed byte helpers for Strings / Blobs (> 6 bytes) ----

pub open spec fn spec_words_for_bytes(byte_len: nat) -> nat {
    if byte_len == 0 { 0 } else { (byte_len + 7) / 8 }
}

pub fn words_for_bytes(byte_len: usize) -> (w: usize)
    requires
        byte_len <= usize::MAX - 7,
    ensures
        w as nat == spec_words_for_bytes(byte_len as nat),
        byte_len == 0 ==> w == 0,
        byte_len > 0 ==> w >= 1 && (w as nat) * 8 >= (byte_len as nat),
{
    if byte_len == 0 {
        0
    } else {
        (byte_len + 7) / 8
    }
}

pub fn write_bytes_to_arena(
    arena: &mut Arena,
    start_word: usize,
    bytes: &[u8],
)
    requires
        old(arena).wf(),
        old(arena).freeze_watermark <= start_word,
        bytes@.len() <= usize::MAX - 7,
        start_word + spec_words_for_bytes(bytes@.len() as nat) <= old(arena).words@.len(),
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() == old(arena).words@.len(),
        final(arena).free_lists@ == old(arena).free_lists@,
        forall |i: int| 0 <= i < start_word ==> final(arena).words@[i] == old(arena).words@[i],
        forall |i: int| start_word + spec_words_for_bytes(bytes@.len() as nat) <= i < final(arena).words@.len()
            ==> final(arena).words@[i] == old(arena).words@[i],
{
    let blen = bytes.len();
    let wcount = words_for_bytes(blen);
    let arena_total = arena.len();
    let mut w: usize = 0;
    while w < wcount
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.words@.len() == old(arena).words@.len(),
            arena_total == arena.words@.len(),
            arena.free_lists@ == old(arena).free_lists@,
            arena.freeze_watermark <= start_word,
            blen == bytes@.len(),
            wcount == spec_words_for_bytes(blen as nat),
            start_word + wcount <= arena_total,
            w <= wcount,
            forall |i: int| 0 <= i < start_word ==> arena.words@[i] == old(arena).words@[i],
            forall |i: int| start_word + wcount <= i < arena.words@.len() ==> arena.words@[i] == old(arena).words@[i],
        decreases wcount - w,
    {
        let base = w * 8;
        let mut word: u64 = 0u64;
        let mut k: usize = 0;
        while k < 8
            invariant
                k <= 8,
                w < wcount,
                base == w * 8,
                blen == bytes@.len(),
            decreases 8 - k,
        {
            if base + k < blen {
                let b = bytes[base + k] as u64;
                let shift = (k * 8) as u64;
                word = word | (b << shift);
            }
            k = k + 1;
        }
        arena.write_word_mutable(start_word + w, word);
        w = w + 1;
    }
}

pub fn read_bytes_from_arena(
    arena: &Arena,
    start_word: usize,
    byte_len: usize,
) -> (out: Vec<u8>)
    requires
        arena.wf(),
        byte_len <= usize::MAX - 7,
        start_word + spec_words_for_bytes(byte_len as nat) <= arena.words@.len(),
    ensures
        out@.len() == byte_len,
{
    let mut out: Vec<u8> = Vec::with_capacity(byte_len);
    let wcount = words_for_bytes(byte_len);
    let arena_total = arena.len();
    let mut w: usize = 0;
    while w < wcount
        invariant
            arena.wf(),
            w <= wcount,
            wcount == spec_words_for_bytes(byte_len as nat),
            arena_total == arena.words@.len(),
            start_word + wcount <= arena_total,
            out@.len() <= byte_len,
            w < wcount ==> out@.len() == w * 8,
            w == wcount ==> out@.len() == byte_len,
        decreases wcount - w,
    {
        let word = arena.read_word(start_word + w);
        let mut k: usize = 0;
        while k < 8 && out.len() < byte_len
            invariant
                k <= 8,
                w < wcount,
                wcount == spec_words_for_bytes(byte_len as nat),
                out@.len() <= byte_len,
                out@.len() < byte_len ==> out@.len() == w * 8 + k,
                out@.len() == byte_len ==> w + 1 == wcount,
            decreases 8 - k,
        {
            let shift = (k * 8) as u64;
            let byte = ((word >> shift) & 0xFFu64) as u8;
            out.push(byte);
            k = k + 1;
        }
        w = w + 1;
    }
    out
}

/// Rebase a `Val64` (if it is a `Ref44`) when copying/moving it from `from_slot_idx` to `to_slot_idx`.
/// Non-Ref44 values (immediates, inline strings/bytes, f64, etc.) are returned unchanged.
pub fn rebase_val64(
    val: Val64,
    from_slot_idx: usize,
    to_slot_idx: usize,
    arena_len: usize,
    require_backward: bool,
) -> (res: Option<Val64>)
    requires
        from_slot_idx < arena_len,
    ensures
        match res {
            Some(v) => {
                spec_val_tag(v.raw) == spec_val_tag(val.raw)
                && (spec_val_tag(val.raw) != ValTag::Ref44 ==> v.raw == val.raw)
                && (spec_val_tag(val.raw) == ValTag::Ref44 ==> (
                    spec_decode_ref44_kind(v.raw) == spec_decode_ref44_kind(val.raw)
                    && spec_rel_target(to_slot_idx as nat, spec_decode_ref44_rel(v.raw) as int)
                        == spec_rel_target(from_slot_idx as nat, spec_decode_ref44_rel(val.raw) as int)
                ))
            },
            None => true,
        },
{
    match val_tag(val) {
        ValTag::Ref44 => {
            let (kind, rel) = decode_ref44(val);
            let target = match resolve_rel_addr(from_slot_idx, rel, arena_len, false) {
                Some(t) => t,
                None => return None,
            };
            if require_backward && target >= to_slot_idx {
                return None;
            }
            make_rel_ref(kind, to_slot_idx, target)
        },
        _ => Some(val),
    }
}

} // verus!
