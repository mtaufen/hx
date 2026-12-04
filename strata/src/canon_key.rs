use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::hash::*;
use crate::node::*;
use crate::shape::*;

verus! {

// ============================================================================
// Canonical Value Key Hashing, Ordering & Equality (Anti-Cycle Bounded)
// ============================================================================

pub const MAX_KEY_DEPTH: usize = 64;

/// Extract a Val64's raw bytes if it is a String (inline or heap) or Binary (inline or heap).
/// Used for canonical hashing & lexicographical ordering.
pub fn read_str_or_bin_bytes(arena: &Arena, ref_base_idx: usize, val: Val64) -> (res: Option<Vec<u8>>)
    requires
        arena.wf(),
    ensures
        true,
{
    match val_tag(val) {
        ValTag::InlineStr | ValTag::InlineBin => {
            let mut buf = [0u8; 6];
            let len = decode_inline_bytes(val, &mut buf);
            let mut out: Vec<u8> = Vec::with_capacity(len);
            let mut i: usize = 0;
            while i < len
                invariant
                    i <= len && len <= 6,
                    out@.len() == i,
                decreases len - i,
            {
                out.push(buf[i]);
                i = i + 1;
            }
            Some(out)
        },
        ValTag::Ref44 => {
            let (kind, rel) = decode_ref44(val);
            if kind != KIND_STR && kind != KIND_BIN {
                return None;
            }
            let arena_len = arena.len();
            if ref_base_idx >= arena_len {
                return None;
            }
            let addr = match resolve_rel_addr(ref_base_idx, rel, arena_len, false) {
                Some(a) => a,
                None => return None,
            };
            let hdr = arena.read_word(addr);
            if header_kind(hdr) != kind {
                return None;
            }
            let blen_u64 = header_len(hdr);
            if blen_u64 > (usize::MAX - 8) as u64 {
                return None;
            }
            let blen = blen_u64 as usize;
            let wcount = words_for_bytes(blen);
            if addr + 1 > arena_len || wcount > arena_len - (addr + 1) {
                return None;
            }
            Some(read_bytes_from_arena(arena, addr + 1, blen))
        },
        _ => None,
    }
}

/// Canonical 32-bit hash of any Val64 key (for 16-way HAMT routing).
/// Note: `ref_base_idx` is the word index where `val` is stored (or `arena.len()` for root/detached Ref44?
/// Actually, in relative-offset Arenas, every `Ref44` inside a node has `ref_base_idx` = word index of that slot;
/// for an external lookup key `val` that is a detached `Ref44` relative to 0 or `base_idx`, we pass `ref_base_idx`!).
pub fn val_key_hash(arena: &Arena, ref_base_idx: usize, val: Val64) -> u32
    requires arena.wf(),
{
    match val_tag(val) {
        ValTag::InlineStr | ValTag::InlineBin => {
            let mut buf = [0u8; 6];
            let len = decode_inline_bytes(val, &mut buf);
            let mut slice_vec: Vec<u8> = Vec::with_capacity(len + 1);
            let tag_b: u8 = match val_tag(val) {
                ValTag::InlineStr => KIND_STR,
                _ => KIND_BIN,
            };
            slice_vec.push(tag_b);
            let mut i: usize = 0;
            while i < len
                invariant i <= len && len <= 6,
                decreases len - i,
            {
                slice_vec.push(buf[i]);
                i = i + 1;
            }
            xxh32(slice_vec.as_slice(), 0u32)
        },
        ValTag::Ref44 => {
            let (kind, _) = decode_ref44(val);
            if kind == KIND_STR || kind == KIND_BIN {
                match read_str_or_bin_bytes(arena, ref_base_idx, val) {
                    Some(bytes) => {
                        if bytes.len() >= usize::MAX {
                            return 0u32;
                        }
                        let mut buf: Vec<u8> = Vec::with_capacity(bytes.len() + 1);
                        buf.push(kind);
                        let mut i: usize = 0;
                        while i < bytes.len()
                            invariant i <= bytes@.len(),
                            decreases bytes@.len() - i,
                        {
                            buf.push(bytes[i]);
                            i = i + 1;
                        }
                        xxh32(buf.as_slice(), 0u32)
                    },
                    None => 0u32,
                }
            } else {
                // Hash raw 8 bytes of Val64 for other ref types or fallback
                let mut raw_bytes: [u8; 8] = [0u8; 8];
                let mut k: usize = 0;
                while k < 8
                    invariant k <= 8,
                    decreases 8 - k,
                {
                    let shift = (k * 8) as u64;
                    #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                    let b = ((val.raw >> shift) & 0xFFu64) as u8;
                    raw_bytes[k] = b;
                    k = k + 1;
                }
                xxh32(&raw_bytes, 0u32)
            }
        },
        _ => {
            // Immediate scalar (F64, I48, Nil, Bool, EmptyVec, EmptyMap): hash canonical 8 bytes
            let mut raw_bytes: [u8; 8] = [0u8; 8];
            let mut k: usize = 0;
            while k < 8
                invariant k <= 8,
                decreases 8 - k,
            {
                let shift = (k * 8) as u64;
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let b = ((val.raw >> shift) & 0xFFu64) as u8;
                raw_bytes[k] = b;
                k = k + 1;
            }
            xxh32(&raw_bytes, 0u32)
        },
    }
}

/// Canonical equality between `a` (stored at `a_base`) and `b` (stored at `b_base`).
pub fn val_key_eq(
    arena: &Arena,
    a_base: usize,
    a: Val64,
    b_base: usize,
    b: Val64,
) -> bool
    requires arena.wf(),
{
    let ta = val_tag(a);
    let tb = val_tag(b);
    match (ta, tb) {
        (ValTag::Ref44, ValTag::Ref44) => {
            let (ka, ra) = decode_ref44(a);
            let (kb, rb) = decode_ref44(b);
            if ka != kb {
                return false;
            }
            let arena_len = arena.len();
            if a_base >= arena_len || b_base >= arena_len {
                return false;
            }
            let aa = match resolve_rel_addr(a_base, ra, arena_len, false) {
                Some(x) => x,
                None => return false,
            };
            let bb = match resolve_rel_addr(b_base, rb, arena_len, false) {
                Some(x) => x,
                None => return false,
            };
            if aa == bb {
                return true;
            }
            if ka == KIND_STR || ka == KIND_BIN {
                match (read_str_or_bin_bytes(arena, a_base, a), read_str_or_bin_bytes(arena, b_base, b)) {
                    (Some(ba), Some(bb_bytes)) => bytes_eq(ba.as_slice(), bb_bytes.as_slice()),
                    _ => false,
                }
            } else if ka == KIND_I64 || ka == KIND_U64 {
                if arena_len - aa >= 2 && arena_len - bb >= 2 {
                    arena.read_word(aa) == arena.read_word(bb)
                        && arena.read_word(aa + 1) == arena.read_word(bb + 1)
                } else {
                    false
                }
            } else if ka == KIND_DEC128 {
                if arena_len - aa >= 3 && arena_len - bb >= 3 {
                    arena.read_word(aa) == arena.read_word(bb)
                        && arena.read_word(aa + 1) == arena.read_word(bb + 1)
                        && arena.read_word(aa + 2) == arena.read_word(bb + 2)
                } else {
                    false
                }
            } else if ka == KIND_BIGINT {
                let ha = arena.read_word(aa);
                let hb = arena.read_word(bb);
                if ha != hb {
                    return false;
                }
                let limbs_u64 = header_len(ha);
                if limbs_u64 > (usize::MAX - 2) as u64 {
                    return false;
                }
                let limbs = limbs_u64 as usize;
                if arena_len - aa < 1 + limbs || arena_len - bb < 1 + limbs {
                    return false;
                }
                let mut i: usize = 0;
                while i < limbs
                    invariant
                        arena.wf(),
                        arena_len == arena.words@.len(),
                        i <= limbs,
                        aa + 1 + limbs <= arena_len,
                        bb + 1 + limbs <= arena_len,
                    decreases limbs - i,
                {
                    if arena.read_word(aa + 1 + i) != arena.read_word(bb + 1 + i) {
                        return false;
                    }
                    i = i + 1;
                }
                true
            } else {
                false
            }
        },
        (ValTag::Ref44, _) => false,
        (_, ValTag::Ref44) => false,
        _ => a.raw == b.raw,
    }
}

/// Canonical lexicographical byte comparison for sorting map/set keys deterministically.
/// Returns `< 0` if `a < b`, `0` if `a == b`, `> 0` if `a > b`.
pub fn val_key_cmp_bytes(a_bytes: &[u8], b_bytes: &[u8]) -> (ord: i8)
    ensures
        ord == 0i8 <==> a_bytes@ == b_bytes@,
{
    let min_len = if a_bytes.len() < b_bytes.len() { a_bytes.len() } else { b_bytes.len() };
    let mut i: usize = 0;
    while i < min_len
        invariant
            i <= min_len,
            min_len <= a_bytes@.len() && min_len <= b_bytes@.len(),
            forall |k: int| 0 <= k < i ==> a_bytes@[k] == b_bytes@[k],
        decreases min_len - i,
    {
        let ca = a_bytes[i];
        let cb = b_bytes[i];
        if ca < cb {
            assert(a_bytes@ != b_bytes@);
            return -1i8;
        } else if ca > cb {
            assert(a_bytes@ != b_bytes@);
            return 1i8;
        }
        i = i + 1;
    }
    if a_bytes.len() < b_bytes.len() {
        assert(a_bytes@ != b_bytes@);
        -1i8
    } else if a_bytes.len() > b_bytes.len() {
        assert(a_bytes@ != b_bytes@);
        1i8
    } else {
        assert(a_bytes@ =~= b_bytes@);
        0i8
    }
}

} // verus!
