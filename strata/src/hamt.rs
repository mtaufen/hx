use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::node::*;
use crate::canon_key::*;

verus! {

// ============================================================================
// 16-Way Hybrid CHAMP HAMT (Mutable In-Place + Frozen CoW + Secure Delete)
// ============================================================================
//
// Node layout at `node_addr` in Arena:
//   Word 0: header = pack_header(KIND_MAP, shift, entry_count)
//           shift in {0, 4, 8, 12, 16, 20, 24, 28}; shift == 32 is collision node.
//   Word 1: masks = (leaf_mask as u64) | ((branch_mask as u64) << 16)
//           Invariant: (leaf_mask & branch_mask) == 0.
//           For shift == 32 (collision): masks == 0, followed by `entry_count` (key, val) pairs.
//   Words 2 .. 2 + 2*L:       L inline (key: Val64, val: Val64) pairs in ascending nibble order
//   Words 2 + 2*L .. 2+2*L+B: B child branch Val64 refs (Ref44 KIND_MAP) in ascending nibble order
//
// Note on relative offsets:
//   Each key/val/child at word index `slot_idx` has its `Ref44` relative to `slot_idx`.
//   Whenever a slot is moved from `old_idx` to `new_idx`, `rebase_val64` adjusts its `Ref44`!

pub const HAMT_MAX_SHIFT: u8 = 32;

pub fn popcount16_spec_helper() {}

pub open spec fn popcount16_spec(mask: u16) -> nat {
    popcount16_rec(mask, 0)
}

pub open spec fn popcount16_rec(mask: u16, i: u16) -> nat
    decreases 16 - i,
{
    if i >= 16 { 0 }
    else {
        (if ((mask >> i) & 1u16) != 0u16 { 1nat } else { 0nat }) + popcount16_rec(mask, (i + 1) as u16)
    }
}

pub fn popcount16_verified(mask: u16) -> (cnt: usize)
    ensures
        cnt <= 16,
        cnt as nat == popcount16_spec(mask),
{
    let mut c: usize = 0;
    let mut i: u16 = 0;
    while i < 16u16
        invariant
            i <= 16u16,
            c <= i as usize,
            c as nat + popcount16_rec(mask, i) == popcount16_spec(mask),
        decreases 16u16 - i,
    {
        if ((mask >> i) & 1u16) != 0u16 {
            c = c + 1;
        }
        i = i + 1u16;
    }
    c
}

pub fn mask_index_verified(mask: u16, slot: u8) -> (idx: usize)
    requires slot < 16,
    ensures
        idx < 16,
        idx as nat + popcount16_rec(mask, slot as u16) == popcount16_spec(mask),
        ((mask >> (slot as u16)) & 1u16) != 0u16 ==> (idx as nat) < popcount16_spec(mask),
{
    let mut c: usize = 0;
    let mut i: u8 = 0;
    while i < slot
        invariant
            i <= slot && slot < 16,
            c <= i as usize,
            c as nat + popcount16_rec(mask, i as u16) == popcount16_spec(mask),
        decreases slot - i,
    {
        if ((mask >> (i as u16)) & 1u16) != 0u16 {
            c = c + 1;
        }
        i = i + 1u8;
    }
    if ((mask >> (slot as u16)) & 1u16) != 0u16 {
        assert(popcount16_rec(mask, slot as u16) >= 1);
    }
    c
}

#[inline(always)]
pub fn hamt_nibble(hash: u32, shift: u8) -> (nib: u8)
    requires shift < 32,
    ensures nib < 16,
{
    let s = shift as u32;
    let n = ((hash >> s) & 0xFu32) as u8;
    assert(n < 16u8) by (bit_vector)
        requires n == ((hash >> s) & 0xFu32) as u8;
    n
}

pub open spec fn spec_hamt_node_words(leaf_cnt: nat, branch_cnt: nat, shift: u8) -> nat {
    2 + 2 * leaf_cnt + branch_cnt
}

/// Read `(shift, leaf_mask, branch_mask, leaf_cnt, branch_cnt)` and validate node bounds.
pub fn hamt_read_node_meta(arena: &Arena, node_addr: usize) -> (res: Option<(u8, u16, u16, usize, usize)>)
    requires arena.wf(),
    ensures
        match res {
            Some((shift, lmask, bmask, lcnt, bcnt)) => {
                node_addr + 2 <= arena.words@.len()
                && spec_header_kind(arena.words@[node_addr as int]) == KIND_MAP
                && lcnt <= 16 && bcnt <= 16
                && shift <= 32
                && (shift < 32 ==> (
                    lcnt as nat == popcount16_spec(lmask)
                    && bcnt as nat == popcount16_spec(bmask)
                    && (lmask & bmask) == 0u16
                    && node_addr + 2 + 2 * lcnt + bcnt <= arena.words@.len()
                ))
                && (shift == 32 ==> (
                    bcnt == 0
                    && node_addr + 2 + 2 * lcnt <= arena.words@.len()
                ))
            },
            None => true,
        },
{
    let total = arena.len();
    if total < 2 || node_addr > total - 2 {
        return None;
    }
    let hdr = arena.read_word(node_addr);
    if header_kind(hdr) != KIND_MAP {
        return None;
    }
    let shift = header_flags(hdr);
    if shift > 32 {
        return None;
    }
    if shift == 32 {
        let cnt_u64 = header_len(hdr);
        if cnt_u64 > 16u64 {
            return None;
        }
        let lcnt = cnt_u64 as usize;
        if 2 + 2 * lcnt > total - node_addr {
            return None;
        }
        return Some((32u8, 0u16, 0u16, lcnt, 0usize));
    }
    let masks = arena.read_word(node_addr + 1);
    #[cfg_attr(verus_keep_ghost, verifier::truncate)]
    let lmask = (masks & 0xFFFFu64) as u16;
    #[cfg_attr(verus_keep_ghost, verifier::truncate)]
    let bmask = ((masks >> 16u64) & 0xFFFFu64) as u16;
    if (lmask & bmask) != 0u16 {
        return None;
    }
    let lcnt = popcount16_verified(lmask);
    let bcnt = popcount16_verified(bmask);
    if 2 + 2 * lcnt + bcnt > total - node_addr {
        return None;
    }
    Some((shift, lmask, bmask, lcnt, bcnt))
}

/// Lookup a key in a HAMT subtree rooted at `node_addr`.
/// Returns `Some((val_slot_addr, val))` if found (`val` is stored at `val_slot_addr` so any `Ref44` is relative to `val_slot_addr`).
pub fn hamt_get(
    arena: &Arena,
    start_node_addr: usize,
    key_base: usize,
    key: Val64,
    key_hash: u32,
) -> (res: Option<(usize, Val64)>)
    requires
        arena.wf(),
    ensures
        match res {
            Some((slot_addr, v)) => slot_addr < arena.words@.len() && arena.words@[slot_addr as int] == v.raw,
            None => true,
        },
{
    let mut cur_addr = start_node_addr;
    let mut expected_shift: u8 = 0;
    let mut steps: usize = 0;
    while steps < 10
        invariant
            arena.wf(),
            steps <= 10,
        decreases 10 - steps,
    {
        let meta = match hamt_read_node_meta(arena, cur_addr) {
            Some(m) => m,
            None => return None,
        };
        let (shift, lmask, bmask, lcnt, bcnt) = meta;
        let arena_len_cur = arena.len();
        if shift == 32 {
            let mut i: usize = 0;
            while i < lcnt
                invariant
                    arena.wf(),
                    arena_len_cur == arena.words@.len(),
                    i <= lcnt && lcnt <= 16,
                    cur_addr + 2 + 2 * lcnt <= arena_len_cur,
                decreases lcnt - i,
            {
                let k_slot = cur_addr + 2 + 2 * i;
                let k_val = Val64 { raw: arena.read_word(k_slot) };
                if val_key_eq(arena, k_slot, k_val, key_base, key) {
                    let v_slot = k_slot + 1;
                    let v_val = Val64 { raw: arena.read_word(v_slot) };
                    return Some((v_slot, v_val));
                }
                i = i + 1;
            }
            return None;
        }
        let _ = expected_shift;
        let nib = hamt_nibble(key_hash, shift);
        let bit = 1u16 << (nib as u16);
        if (lmask & bit) != 0u16 {
            assert(((lmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
                requires nib < 16u8, (lmask & (1u16 << (nib as u16))) != 0u16;
            let lidx = mask_index_verified(lmask, nib);
            assert(lidx < lcnt && cur_addr + 2 + 2 * lcnt <= arena_len_cur);
            let k_slot = cur_addr + 2 + 2 * lidx;
            let k_val = Val64 { raw: arena.read_word(k_slot) };
            if val_key_eq(arena, k_slot, k_val, key_base, key) {
                let v_slot = k_slot + 1;
                let v_val = Val64 { raw: arena.read_word(v_slot) };
                return Some((v_slot, v_val));
            } else {
                return None;
            }
        } else if (bmask & bit) != 0u16 {
            assert(((bmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
                requires nib < 16u8, (bmask & (1u16 << (nib as u16))) != 0u16;
            let bidx = mask_index_verified(bmask, nib);
            assert(bidx < bcnt && cur_addr + 2 + 2 * lcnt + bcnt <= arena_len_cur);
            let child_slot = cur_addr + 2 + 2 * lcnt + bidx;
            let child_ref = Val64 { raw: arena.read_word(child_slot) };
            match val_tag(child_ref) {
                ValTag::Ref44 => {
                    let (ckind, crel) = decode_ref44(child_ref);
                    if ckind != KIND_MAP {
                        return None;
                    }
                    let arena_len = arena.len();
                    let next_addr = match resolve_rel_addr(child_slot, crel, arena_len, false) {
                        Some(a) => a,
                        None => return None,
                    };
                    cur_addr = next_addr;
                    expected_shift = if expected_shift < 28 { expected_shift + 4 } else { 32 };
                },
                _ => return None,
            }
        } else {
            return None;
        }
        steps = steps + 1;
    }
    None
}

/// Allocate a 1-entry HAMT node for `(key, val)`.
/// `key_base` and `val_base` are the current Arena slot indices (or 0 if immediate) of `key` and `val`.
pub fn hamt_alloc_single(
    arena: &mut Arena,
    shift: u8,
    key_hash: u32,
    key_base: usize,
    key: Val64,
    val_base: usize,
    val: Val64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        shift < 32,
        old(arena).words@.len() + 4 <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => final(arena).freeze_watermark <= addr && addr + 4 <= final(arena).words@.len(),
            None => true,
        },
{
    let nib = hamt_nibble(key_hash, shift);
    let lmask = 1u16 << (nib as u16);
    let addr = arena.alloc_words(4);
    let arena_len = arena.len();
    let k_slot = addr + 2;
    let v_slot = addr + 3;
    let rebased_k = if val_tag(key) == ValTag::Ref44 {
        if key_base >= arena_len {
            let _ = arena.try_free_words(addr, 4, false);
            return None;
        }
        match rebase_val64(key, key_base, k_slot, arena_len, false) {
            Some(rk) => rk,
            None => {
                let _ = arena.try_free_words(addr, 4, false);
                return None;
            }
        }
    } else {
        key
    };
    let rebased_v = if val_tag(val) == ValTag::Ref44 {
        if val_base >= arena_len {
            let _ = arena.try_free_words(addr, 4, false);
            return None;
        }
        match rebase_val64(val, val_base, v_slot, arena_len, false) {
            Some(rv) => rv,
            None => {
                let _ = arena.try_free_words(addr, 4, false);
                return None;
            }
        }
    } else {
        val
    };
    let hdr = pack_header(KIND_MAP, shift, 1u64);
    arena.write_word_mutable(addr, hdr);
    arena.write_word_mutable(addr + 1, lmask as u64);
    arena.write_word_mutable(k_slot, rebased_k.raw);
    arena.write_word_mutable(v_slot, rebased_v.raw);
    Some(addr)
}

/// Helper: merge two distinct keys into a subtrie starting at `shift` (max `shift == 32` collision bucket).
pub fn hamt_merge_two(
    arena: &mut Arena,
    shift: u8,
    h1: u32,
    k1_base: usize,
    k1: Val64,
    v1_base: usize,
    v1: Val64,
    h2: u32,
    k2_base: usize,
    k2: Val64,
    v2_base: usize,
    v2: Val64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        shift <= 32,
        old(arena).words@.len() + 64 <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => final(arena).freeze_watermark <= addr && addr < final(arena).words@.len(),
            None => true,
        },
    decreases 36 - shift,
{
    if shift >= 32 {
        // Collision node at shift == 32: 2 pairs = 2 + 4 = 6 words
        let addr = arena.alloc_words(6);
        let arena_len = arena.len();
        let rk1 = if val_tag(k1) == ValTag::Ref44 {
            if k1_base >= arena_len { return None; }
            rebase_val64(k1, k1_base, addr + 2, arena_len, false)?
        } else { k1 };
        let rv1 = if val_tag(v1) == ValTag::Ref44 {
            if v1_base >= arena_len { return None; }
            rebase_val64(v1, v1_base, addr + 3, arena_len, false)?
        } else { v1 };
        let rk2 = if val_tag(k2) == ValTag::Ref44 {
            if k2_base >= arena_len { return None; }
            rebase_val64(k2, k2_base, addr + 4, arena_len, false)?
        } else { k2 };
        let rv2 = if val_tag(v2) == ValTag::Ref44 {
            if v2_base >= arena_len { return None; }
            rebase_val64(v2, v2_base, addr + 5, arena_len, false)?
        } else { v2 };
        arena.write_word_mutable(addr, pack_header(KIND_MAP, 32u8, 2u64));
        arena.write_word_mutable(addr + 1, 0u64);
        arena.write_word_mutable(addr + 2, rk1.raw);
        arena.write_word_mutable(addr + 3, rv1.raw);
        arena.write_word_mutable(addr + 4, rk2.raw);
        arena.write_word_mutable(addr + 5, rv2.raw);
        return Some(addr);
    }

    let n1 = hamt_nibble(h1, shift);
    let n2 = hamt_nibble(h2, shift);
    if n1 != n2 {
        let addr = arena.alloc_words(6);
        let arena_len = arena.len();
        let lmask = (1u16 << (n1 as u16)) | (1u16 << (n2 as u16));
        let (first_kb, first_k, first_vb, first_v, second_kb, second_k, second_vb, second_v) =
            if n1 < n2 {
                (k1_base, k1, v1_base, v1, k2_base, k2, v2_base, v2)
            } else {
                (k2_base, k2, v2_base, v2, k1_base, k1, v1_base, v1)
            };
        let rk1 = if val_tag(first_k) == ValTag::Ref44 {
            if first_kb >= arena_len { return None; }
            rebase_val64(first_k, first_kb, addr + 2, arena_len, false)?
        } else { first_k };
        let rv1 = if val_tag(first_v) == ValTag::Ref44 {
            if first_vb >= arena_len { return None; }
            rebase_val64(first_v, first_vb, addr + 3, arena_len, false)?
        } else { first_v };
        let rk2 = if val_tag(second_k) == ValTag::Ref44 {
            if second_kb >= arena_len { return None; }
            rebase_val64(second_k, second_kb, addr + 4, arena_len, false)?
        } else { second_k };
        let rv2 = if val_tag(second_v) == ValTag::Ref44 {
            if second_vb >= arena_len { return None; }
            rebase_val64(second_v, second_vb, addr + 5, arena_len, false)?
        } else { second_v };
        arena.write_word_mutable(addr, pack_header(KIND_MAP, shift, 2u64));
        arena.write_word_mutable(addr + 1, lmask as u64);
        arena.write_word_mutable(addr + 2, rk1.raw);
        arena.write_word_mutable(addr + 3, rv1.raw);
        arena.write_word_mutable(addr + 4, rk2.raw);
        arena.write_word_mutable(addr + 5, rv2.raw);
        Some(addr)
    } else {
        let next_shift = if shift < 28 { shift + 4 } else { 32 };
        let child_addr = match hamt_merge_two(
            arena, next_shift, h1, k1_base, k1, v1_base, v1, h2, k2_base, k2, v2_base, v2,
        ) {
            Some(c) => c,
            None => return None,
        };
        if arena.len() > usize::MAX - 3 {
            return None;
        }
        let addr = arena.alloc_words(3);
        let arena_len = arena.len();
        assert(addr + 3 <= arena_len);
        let bmask = 1u16 << (n1 as u16);
        let cref = match make_rel_ref(KIND_MAP, addr + 2, child_addr) {
            Some(r) => r,
            None => return None,
        };
        arena.write_word_mutable(addr, pack_header(KIND_MAP, shift, 2u64));
        arena.write_word_mutable(addr + 1, (bmask as u64) << 16u64);
        arena.write_word_mutable(addr + 2, cref.raw);
        Some(addr)
    }
}

/// Helper for `hamt_set` at collision node (`shift == 32`).
fn hamt_set_collision(
    arena: &mut Arena,
    node_addr: usize,
    lcnt: usize,
    key_base: usize,
    key: Val64,
    val_base: usize,
    val: Val64,
    secure_scrub: bool,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        lcnt <= 16,
        node_addr + 2 + 2 * lcnt <= old(arena).words@.len(),
        old(arena).words@.len() <= usize::MAX - 1024,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(out_addr) => out_addr < final(arena).words@.len(),
            None => true,
        },
{
    let old_total_words = 2 + 2 * lcnt;
    let is_mut = arena.is_mutable_addr(node_addr);
    let mut i: usize = 0;
    let arena_len_init = arena.len();
    while i < lcnt
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.words@ == old(arena).words@,
            arena_len_init == arena.words@.len(),
            is_mut == (arena.freeze_watermark <= node_addr && node_addr < arena.words@.len()),
            i <= lcnt && lcnt <= 16,
            old_total_words == 2 + 2 * lcnt,
            node_addr + 2 + 2 * lcnt <= arena_len_init,
        decreases lcnt - i,
    {
        let k_slot = node_addr + 2 + 2 * i;
        let k_val = Val64 { raw: arena.read_word(k_slot) };
        if val_key_eq(arena, k_slot, k_val, key_base, key) {
            let v_slot = k_slot + 1;
            let arena_len = arena.len();
            let rv = if val_tag(val) == ValTag::Ref44 {
                if val_base >= arena_len { return None; }
                match rebase_val64(val, val_base, v_slot, arena_len, false) {
                    Some(r) => r,
                    None => return None,
                }
            } else { val };
            if is_mut {
                arena.write_word_mutable(v_slot, rv.raw);
                return Some(node_addr);
            } else {
                if arena_len > usize::MAX - old_total_words { return None; }
                let new_addr = arena.alloc_words(old_total_words);
                let new_len = arena.len();
                let new_v_slot = new_addr + 2 + 2 * i + 1;
                let rv2 = if val_tag(val) == ValTag::Ref44 {
                    if val_base >= new_len { return None; }
                    rebase_val64(val, val_base, new_v_slot, new_len, false)?
                } else { val };
                arena.write_word_mutable(new_addr, arena.read_word(node_addr));
                arena.write_word_mutable(new_addr + 1, 0u64);
                let mut j: usize = 0;
                while j < lcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + 2 + 2 * lcnt <= new_len,
                        node_addr + 2 + 2 * lcnt <= new_len,
                        node_addr < old(arena).freeze_watermark,
                        new_v_slot == new_addr + 2 + 2 * i + 1,
                        i < lcnt,
                        j <= lcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases lcnt - j,
                {
                    let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                    let rk = rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false)?;
                    arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
                    if j == i {
                        arena.write_word_mutable(new_v_slot, rv2.raw);
                    } else {
                        let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                        let rv_j = rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false)?;
                        arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv_j.raw);
                    }
                    j = j + 1;
                }
                return Some(new_addr);
            }
        }
        i = i + 1;
    }
    if lcnt >= 16 { return None; }
    let new_words = old_total_words + 2;
    if arena.len() > usize::MAX - new_words { return None; }
    let new_addr = arena.alloc_words(new_words);
    let new_len = arena.len();
    arena.write_word_mutable(new_addr, pack_header(KIND_MAP, 32u8, (lcnt + 1) as u64));
    arena.write_word_mutable(new_addr + 1, 0u64);
    let mut j: usize = 0;
    while j < lcnt
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= new_addr,
            new_len == arena.words@.len(),
            new_len >= old(arena).words@.len(),
            new_addr + 2 + 2 * lcnt + 2 <= new_len,
            node_addr + 2 + 2 * lcnt <= new_len,
            j <= lcnt,
            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
        decreases lcnt - j,
    {
        let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
        let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
        let rk = rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false)?;
        let rv = rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false)?;
        arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
        arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
        j = j + 1;
    }
    let rk_new = if val_tag(key) == ValTag::Ref44 {
        if key_base >= new_len { return None; }
        rebase_val64(key, key_base, new_addr + 2 + 2 * lcnt, new_len, false)?
    } else { key };
    let rv_new = if val_tag(val) == ValTag::Ref44 {
        if val_base >= new_len { return None; }
        rebase_val64(val, val_base, new_addr + 2 + 2 * lcnt + 1, new_len, false)?
    } else { val };
    arena.write_word_mutable(new_addr + 2 + 2 * lcnt, rk_new.raw);
    arena.write_word_mutable(new_addr + 2 + 2 * lcnt + 1, rv_new.raw);
    if is_mut {
        let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
    }
    Some(new_addr)
}

/// Hybrid HAMT Insert / Update (`hamt_set`):
/// - When `node_addr >= freeze_watermark`:
///   - Value overwrite on existing key: **O(1) single-word in-place write**!
///   - Child branch pointer update: **O(1) single-word in-place write**!
///   - Node resize (insert new slot / promote leaf->branch): allocates resized node & frees old mutable node (with optional secure scrub)!
/// - When `node_addr < freeze_watermark`:
///   - Pure CoW path-copying, preserving every frozen word identically!
pub fn hamt_set(
    arena: &mut Arena,
    node_addr: usize,
    key_base: usize,
    key: Val64,
    key_hash: u32,
    val_base: usize,
    val: Val64,
    expected_shift: u8,
    secure_scrub: bool,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        expected_shift <= 32,
        old(arena).words@.len() <= usize::MAX - 1024,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(out_addr) => out_addr < final(arena).words@.len(),
            None => true,
        },
    decreases 36 - expected_shift,
{
    let meta = match hamt_read_node_meta(arena, node_addr) {
        Some(m) => m,
        None => return None,
    };
    let (shift, lmask, bmask, lcnt, bcnt) = meta;
    if shift != expected_shift {
        return None;
    }
    let old_total_words = 2 + 2 * lcnt + bcnt;
    let is_mut = arena.is_mutable_addr(node_addr);

    if shift == 32 {
        return hamt_set_collision(arena, node_addr, lcnt, key_base, key, val_base, val, secure_scrub);
    }

    let nib = hamt_nibble(key_hash, shift);
    let bit = 1u16 << (nib as u16);

    if (lmask & bit) != 0u16 {
        assert(((lmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
            requires nib < 16u8, (lmask & (1u16 << (nib as u16))) != 0u16;
        let lidx = mask_index_verified(lmask, nib);
        let k_slot = node_addr + 2 + 2 * lidx;
        let k_val = Val64 { raw: arena.read_word(k_slot) };

        if val_key_eq(arena, k_slot, k_val, key_base, key) {
            // Case 1: Key already in this leaf!
            if is_mut {
                let v_slot = k_slot + 1;
                let arena_len = arena.len();
                let rv = if val_tag(val) == ValTag::Ref44 {
                    if val_base >= arena_len { return None; }
                    rebase_val64(val, val_base, v_slot, arena_len, false)?
                } else { val };
                arena.write_word_mutable(v_slot, rv.raw);
                return Some(node_addr);
            } else {
                // CoW clone of node with updated value at lidx
                if arena.len() > usize::MAX - old_total_words { return None; }
                let new_addr = arena.alloc_words(old_total_words);
                let new_len = arena.len();
                arena.write_word_mutable(new_addr, arena.read_word(node_addr));
                arena.write_word_mutable(new_addr + 1, arena.read_word(node_addr + 1));
                let mut j: usize = 0;
                while j < lcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + old_total_words <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        j <= lcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases lcnt - j,
                {
                    let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                    let rk = rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false)?;
                    arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
                    if j == lidx {
                        let rv = if val_tag(val) == ValTag::Ref44 {
                            if val_base >= new_len { return None; }
                            rebase_val64(val, val_base, new_addr + 2 + 2 * j + 1, new_len, false)?
                        } else { val };
                        arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
                    } else {
                        let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                        let rv = rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false)?;
                        arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
                    }
                    j = j + 1;
                }
                let mut b: usize = 0;
                while b < bcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + old_total_words <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        b <= bcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases bcnt - b,
                {
                    let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                    let rc = rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, new_addr + 2 + 2 * lcnt + b, new_len, false)?;
                    arena.write_word_mutable(new_addr + 2 + 2 * lcnt + b, rc.raw);
                    b = b + 1;
                }
                return Some(new_addr);
            }
        } else {
            // Case 2: Collision on this nibble! Push existing leaf + new entry down into child branch.
            if arena.len() > usize::MAX - 256 { return None; }
            let v_slot = k_slot + 1;
            let old_v = Val64 { raw: arena.read_word(v_slot) };
            let old_h = val_key_hash(arena, k_slot, k_val);
            let next_shift = if shift < 28 { shift + 4 } else { 32 };
            let child_addr = match hamt_merge_two(
                arena, next_shift, old_h, k_slot, k_val, v_slot, old_v, key_hash, key_base, key, val_base, val,
            ) {
                Some(c) => c,
                None => return None,
            };
            // Now replace leaf `lidx` with branch at `bidx` (node shrinks by 1 word: -2 leaves +1 branch)
            let new_lmask = lmask ^ bit;
            let new_bmask = bmask | bit;
            let new_lcnt = popcount16_verified(new_lmask);
            let new_bcnt = popcount16_verified(new_bmask);
            if new_lcnt != lcnt - 1 || new_bcnt != bcnt + 1 { return None; }
            let new_total = 2 + 2 * new_lcnt + new_bcnt;
            if arena.len() > usize::MAX - new_total { return None; }
            let new_addr = arena.alloc_words(new_total);
            let new_len = arena.len();
            assert(((new_bmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
                requires nib < 16u8, new_bmask == (bmask | (1u16 << (nib as u16)));
            let bidx = mask_index_verified(new_bmask, nib);
            let old_cnt = header_len(arena.read_word(node_addr));
            let new_cnt = if old_cnt < 0x0000_FFFF_FFFF_FFFFu64 { old_cnt + 1 } else { 0x0000_FFFF_FFFF_FFFFu64 };
            arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, new_cnt));
            arena.write_word_mutable(new_addr + 1, (new_lmask as u64) | ((new_bmask as u64) << 16u64));

            // Copy leaves skipping lidx
            let mut j: usize = 0;
            let mut dst: usize = 0;
            while j < lcnt
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                    new_addr + new_total <= new_len,
                    node_addr + old_total_words <= new_len,
                    old_total_words == 2 + 2 * lcnt + bcnt,
                    new_total == 2 + 2 * new_lcnt + new_bcnt,
                    new_lcnt == lcnt - 1,
                    lidx < lcnt,
                    j <= lcnt,
                    dst <= new_lcnt,
                    j <= lidx ==> dst == j,
                    j > lidx ==> dst == j - 1,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases lcnt - j,
            {
                if j != lidx {
                    let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                    let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                    let rk = rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * dst, new_len, false)?;
                    let rv = rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * dst + 1, new_len, false)?;
                    arena.write_word_mutable(new_addr + 2 + 2 * dst, rk.raw);
                    arena.write_word_mutable(new_addr + 2 + 2 * dst + 1, rv.raw);
                    dst = dst + 1;
                }
                j = j + 1;
            }
            // Copy branches inserting child_addr at bidx
            let mut b: usize = 0;
            let mut bdst: usize = 0;
            while bdst < new_bcnt
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                    new_addr + new_total <= new_len,
                    node_addr + old_total_words <= new_len,
                    old_total_words == 2 + 2 * lcnt + bcnt,
                    new_total == 2 + 2 * new_lcnt + new_bcnt,
                    new_bcnt == bcnt + 1,
                    bidx < new_bcnt,
                    bdst <= new_bcnt,
                    b <= bcnt,
                    bdst <= bidx ==> b == bdst,
                    bdst > bidx ==> b == bdst - 1,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases new_bcnt - bdst,
            {
                let target_slot = new_addr + 2 + 2 * new_lcnt + bdst;
                if bdst == bidx {
                    let cref = make_rel_ref(KIND_MAP, target_slot, child_addr)?;
                    arena.write_word_mutable(target_slot, cref.raw);
                } else {
                    let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                    let rc = rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false)?;
                    arena.write_word_mutable(target_slot, rc.raw);
                    b = b + 1;
                }
                bdst = bdst + 1;
            }
            if is_mut {
                let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
            }
            return Some(new_addr);
        }
    } else if (bmask & bit) != 0u16 {
        // Case 3: Descend into existing branch child!
        assert(((bmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
            requires nib < 16u8, (bmask & (1u16 << (nib as u16))) != 0u16;
        let bidx = mask_index_verified(bmask, nib);
        let child_slot = node_addr + 2 + 2 * lcnt + bidx;
        let child_ref = Val64 { raw: arena.read_word(child_slot) };
        let (ckind, crel) = match val_tag(child_ref) {
            ValTag::Ref44 => decode_ref44(child_ref),
            _ => return None,
        };
        if ckind != KIND_MAP { return None; }
        let old_child_addr = resolve_rel_addr(child_slot, crel, arena.len(), false)?;
        let next_shift = if shift < 28 { shift + 4 } else { 32 };
        let new_child_addr = match hamt_set(
            arena, old_child_addr, key_base, key, key_hash, val_base, val, next_shift, secure_scrub,
        ) {
            Some(a) => a,
            None => return None,
        };

        if is_mut {
            if new_child_addr == old_child_addr {
                return Some(node_addr);
            }
            let new_cref = make_rel_ref(KIND_MAP, child_slot, new_child_addr)?;
            arena.write_word_mutable(child_slot, new_cref.raw);
            return Some(node_addr);
        } else {
            // CoW clone this branch node with updated child pointer at bidx
            if arena.len() > usize::MAX - old_total_words { return None; }
            let new_addr = arena.alloc_words(old_total_words);
            let new_len = arena.len();
            arena.write_word_mutable(new_addr, arena.read_word(node_addr));
            arena.write_word_mutable(new_addr + 1, arena.read_word(node_addr + 1));
            let mut j: usize = 0;
            while j < lcnt
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                    new_addr + old_total_words <= new_len,
                    node_addr + old_total_words <= new_len,
                    old_total_words == 2 + 2 * lcnt + bcnt,
                    j <= lcnt,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases lcnt - j,
            {
                let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                let rk = rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false)?;
                let rv = rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false)?;
                arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
                arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
                j = j + 1;
            }
            let mut b: usize = 0;
            while b < bcnt
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                    new_addr + old_total_words <= new_len,
                    node_addr + old_total_words <= new_len,
                    old_total_words == 2 + 2 * lcnt + bcnt,
                    b <= bcnt,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases bcnt - b,
            {
                let target_slot = new_addr + 2 + 2 * lcnt + b;
                if b == bidx {
                    let cref = make_rel_ref(KIND_MAP, target_slot, new_child_addr)?;
                    arena.write_word_mutable(target_slot, cref.raw);
                } else {
                    let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                    let rc = rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false)?;
                    arena.write_word_mutable(target_slot, rc.raw);
                }
                b = b + 1;
            }
            return Some(new_addr);
        }
    } else {
        // Case 4: Empty nibble slot! Insert new inline leaf (lcnt + 1).
        if lcnt >= 16 { return None; }
        let new_lmask = lmask | bit;
        assert(((new_lmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
            requires nib < 16u8, new_lmask == (lmask | (1u16 << (nib as u16)));
        let insert_idx = mask_index_verified(new_lmask, nib);
        let new_lcnt = popcount16_verified(new_lmask);
        if new_lcnt != lcnt + 1 { return None; }
        let new_total = 2 + 2 * new_lcnt + bcnt;
        if arena.len() > usize::MAX - new_total { return None; }
        let new_addr = arena.alloc_words(new_total);
        let new_len = arena.len();
        let old_cnt = header_len(arena.read_word(node_addr));
        let new_cnt = if old_cnt < 0x0000_FFFF_FFFF_FFFFu64 { old_cnt + 1 } else { 0x0000_FFFF_FFFF_FFFFu64 };
        arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, new_cnt));
        arena.write_word_mutable(new_addr + 1, (new_lmask as u64) | ((bmask as u64) << 16u64));

        let mut src: usize = 0;
        let mut dst: usize = 0;
        while dst < new_lcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                new_addr + new_total <= new_len,
                node_addr + old_total_words <= new_len,
                old_total_words == 2 + 2 * lcnt + bcnt,
                new_total == 2 + 2 * new_lcnt + bcnt,
                new_lcnt == lcnt + 1,
                insert_idx < new_lcnt,
                dst <= new_lcnt,
                src <= lcnt,
                dst <= insert_idx ==> src == dst,
                dst > insert_idx ==> src == dst - 1,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases new_lcnt - dst,
        {
            let dk = new_addr + 2 + 2 * dst;
            let dv = dk + 1;
            if dst == insert_idx {
                let rk = if val_tag(key) == ValTag::Ref44 {
                    if key_base >= new_len { return None; }
                    rebase_val64(key, key_base, dk, new_len, false)?
                } else { key };
                let rv = if val_tag(val) == ValTag::Ref44 {
                    if val_base >= new_len { return None; }
                    rebase_val64(val, val_base, dv, new_len, false)?
                } else { val };
                arena.write_word_mutable(dk, rk.raw);
                arena.write_word_mutable(dv, rv.raw);
            } else {
                let sk = node_addr + 2 + 2 * src;
                let sv = sk + 1;
                let ok = Val64 { raw: arena.read_word(sk) };
                let ov = Val64 { raw: arena.read_word(sv) };
                let rk = rebase_val64(ok, sk, dk, new_len, false)?;
                let rv = rebase_val64(ov, sv, dv, new_len, false)?;
                arena.write_word_mutable(dk, rk.raw);
                arena.write_word_mutable(dv, rv.raw);
                src = src + 1;
            }
            dst = dst + 1;
        }
        let mut b: usize = 0;
        while b < bcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                new_addr + new_total <= new_len,
                node_addr + old_total_words <= new_len,
                old_total_words == 2 + 2 * lcnt + bcnt,
                new_total == 2 + 2 * new_lcnt + bcnt,
                b <= bcnt,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases bcnt - b,
        {
            let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
            let target_slot = new_addr + 2 + 2 * new_lcnt + b;
            let rc = rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false)?;
            arena.write_word_mutable(target_slot, rc.raw);
            b = b + 1;
        }
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
        }
        Some(new_addr)
    }
}

/// Hybrid HAMT Deletion (`hamt_delete`):
/// Returns `Ok(Some(new_node_addr))` if non-empty after deletion,
/// `Ok(None)` if the map became empty (`EmptyMap`), or `Err(())` on invalid node.
/// Reclaims & optionally secure-scrubs mutable nodes!
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
pub fn hamt_delete(
    arena: &mut Arena,
    node_addr: usize,
    key_base: usize,
    key: Val64,
    key_hash: u32,
    expected_shift: u8,
    secure_scrub: bool,
) -> (res: Result<Option<usize>, ()>)
    requires
        old(arena).wf(),
        expected_shift <= 32,
        old(arena).words@.len() <= usize::MAX - 1024,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Ok(Some(out_addr)) => out_addr < final(arena).words@.len(),
            _ => true,
        },
    decreases 36 - expected_shift,
{
    let meta = match hamt_read_node_meta(arena, node_addr) {
        Some(m) => m,
        None => return Err(()),
    };
    let (shift, lmask, bmask, lcnt, bcnt) = meta;
    if shift != expected_shift {
        return Err(());
    }
    let old_total_words = 2 + 2 * lcnt + bcnt;
    let is_mut = arena.is_mutable_addr(node_addr);

    if shift == 32 {
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        let arena_len_init = arena.len();
        while i < lcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.words@ == old(arena).words@,
                arena_len_init == arena.words@.len(),
                i <= lcnt && lcnt <= 16,
                node_addr + 2 + 2 * lcnt <= arena_len_init,
                match found { Some(f) => f < lcnt, None => true },
            decreases lcnt - i,
        {
            let k_slot = node_addr + 2 + 2 * i;
            let k_val = Val64 { raw: arena.read_word(k_slot) };
            if val_key_eq(arena, k_slot, k_val, key_base, key) {
                found = Some(i);
                break;
            }
            i = i + 1;
        }
        let fidx = match found {
            Some(f) => f,
            None => return Ok(Some(node_addr)),
        };
        if lcnt <= 1 {
            if is_mut {
                let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
            }
            return Ok(None);
        }
        let new_lcnt = lcnt - 1;
        let new_total = 2 + 2 * new_lcnt;
        if arena.len() > usize::MAX - new_total { return Err(()); }
        let new_addr = arena.alloc_words(new_total);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_MAP, 32u8, new_lcnt as u64));
        arena.write_word_mutable(new_addr + 1, 0u64);
        let mut j: usize = 0;
        let mut dst: usize = 0;
        while j < lcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                new_addr + new_total <= new_len,
                node_addr + old_total_words <= new_len,
                old_total_words == 2 + 2 * lcnt,
                new_total == 2 + 2 * new_lcnt,
                new_lcnt == lcnt - 1,
                fidx < lcnt,
                j <= lcnt,
                dst <= new_lcnt,
                j <= fidx ==> dst == j,
                j > fidx ==> dst == j - 1,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases lcnt - j,
        {
            if j != fidx {
                let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                let rk = match rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * dst, new_len, false) {
                    Some(r) => r, None => return Err(()),
                };
                let rv = match rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * dst + 1, new_len, false) {
                    Some(r) => r, None => return Err(()),
                };
                arena.write_word_mutable(new_addr + 2 + 2 * dst, rk.raw);
                arena.write_word_mutable(new_addr + 2 + 2 * dst + 1, rv.raw);
                dst = dst + 1;
            }
            j = j + 1;
        }
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
        }
        return Ok(Some(new_addr));
    }

    let nib = hamt_nibble(key_hash, shift);
    let bit = 1u16 << (nib as u16);

    if (lmask & bit) != 0u16 {
        assert(((lmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
            requires nib < 16u8, (lmask & (1u16 << (nib as u16))) != 0u16;
        let lidx = mask_index_verified(lmask, nib);
        let k_slot = node_addr + 2 + 2 * lidx;
        let k_val = Val64 { raw: arena.read_word(k_slot) };
        if !val_key_eq(arena, k_slot, k_val, key_base, key) {
            return Ok(Some(node_addr));
        }
        if lcnt == 1 && bcnt == 0 {
            if is_mut {
                let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
            }
            return Ok(None);
        }
        let new_lmask = lmask ^ bit;
        let new_lcnt = lcnt - 1;
        let new_total = 2 + 2 * new_lcnt + bcnt;
        if arena.len() > usize::MAX - new_total { return Err(()); }
        let new_addr = arena.alloc_words(new_total);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, (new_lcnt + bcnt) as u64));
        arena.write_word_mutable(new_addr + 1, (new_lmask as u64) | ((bmask as u64) << 16u64));
        let mut j: usize = 0;
        let mut dst: usize = 0;
        while j < lcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                new_addr + new_total <= new_len,
                node_addr + old_total_words <= new_len,
                old_total_words == 2 + 2 * lcnt + bcnt,
                new_total == 2 + 2 * new_lcnt + bcnt,
                new_lcnt == lcnt - 1,
                lidx < lcnt,
                j <= lcnt,
                dst <= new_lcnt,
                j <= lidx ==> dst == j,
                j > lidx ==> dst == j - 1,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases lcnt - j,
        {
            if j != lidx {
                let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                let rk = match rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * dst, new_len, false) {
                    Some(r) => r, None => return Err(()),
                };
                let rv = match rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * dst + 1, new_len, false) {
                    Some(r) => r, None => return Err(()),
                };
                arena.write_word_mutable(new_addr + 2 + 2 * dst, rk.raw);
                arena.write_word_mutable(new_addr + 2 + 2 * dst + 1, rv.raw);
                dst = dst + 1;
            }
            j = j + 1;
        }
        let mut b: usize = 0;
        while b < bcnt
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                new_addr + new_total <= new_len,
                node_addr + old_total_words <= new_len,
                old_total_words == 2 + 2 * lcnt + bcnt,
                new_total == 2 + 2 * new_lcnt + bcnt,
                b <= bcnt,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases bcnt - b,
        {
            let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
            let target_slot = new_addr + 2 + 2 * new_lcnt + b;
            let rc = match rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false) {
                Some(r) => r, None => return Err(()),
            };
            arena.write_word_mutable(target_slot, rc.raw);
            b = b + 1;
        }
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
        }
        Ok(Some(new_addr))
    } else if (bmask & bit) != 0u16 {
        assert(((bmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
            requires nib < 16u8, (bmask & (1u16 << (nib as u16))) != 0u16;
        let bidx = mask_index_verified(bmask, nib);
        let child_slot = node_addr + 2 + 2 * lcnt + bidx;
        let child_ref = Val64 { raw: arena.read_word(child_slot) };
        let (ckind, crel) = match val_tag(child_ref) {
            ValTag::Ref44 => decode_ref44(child_ref),
            _ => return Err(()),
        };
        if ckind != KIND_MAP { return Err(()); }
        let old_child_addr = match resolve_rel_addr(child_slot, crel, arena.len(), false) {
            Some(a) => a, None => return Err(()),
        };
        let next_shift = if shift < 28 { shift + 4 } else { 32 };
        let sub_res = hamt_delete(arena, old_child_addr, key_base, key, key_hash, next_shift, secure_scrub)?;
        match sub_res {
            Some(new_child_addr) => {
                // Canonical singleton collapse: if child has only 1 leaf and 0 branches,
                // pull that entry up into our own `lmask` slot (so HAMT shape is 100% canonical).
                let cmeta = match hamt_read_node_meta(arena, new_child_addr) {
                    Some(m) => m,
                    None => return Err(()),
                };
                let (c_shift, _, _, c_lcnt, c_bcnt) = cmeta;
                if c_lcnt == 1 && c_bcnt == 0 {
                    if new_child_addr > arena.len() - 4 { return Err(()); }
                    let ck_slot = new_child_addr + 2;
                    let cv_slot = new_child_addr + 3;
                    let ck = Val64 { raw: arena.read_word(ck_slot) };
                    let cv = Val64 { raw: arena.read_word(cv_slot) };
                    let child_is_mut = arena.is_mutable_addr(new_child_addr);
                    if lcnt == 0 && bcnt == 1 {
                        if arena.len() > usize::MAX - 4 { return Err(()); }
                        let new_addr = arena.alloc_words(4);
                        let new_len = arena.len();
                        let rk = match rebase_val64(ck, ck_slot, new_addr + 2, new_len, false) {
                            Some(r) => r, None => return Err(()),
                        };
                        let rv = match rebase_val64(cv, cv_slot, new_addr + 3, new_len, false) {
                            Some(r) => r, None => return Err(()),
                        };
                        arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, 1u64));
                        arena.write_word_mutable(new_addr + 1, bit as u64);
                        arena.write_word_mutable(new_addr + 2, rk.raw);
                        arena.write_word_mutable(new_addr + 3, rv.raw);
                        if child_is_mut {
                            let _ = arena.try_free_words(new_child_addr, 4, secure_scrub);
                        }
                        if is_mut {
                            let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
                        }
                        return Ok(Some(new_addr));
                    }
                    let new_lmask = lmask | bit;
                    let new_bmask = bmask ^ bit;
                    let new_lcnt = popcount16_verified(new_lmask);
                    let new_bcnt = popcount16_verified(new_bmask);
                    if new_lcnt != lcnt + 1 || new_bcnt != bcnt - 1 {
                        return Err(());
                    }
                    let new_total = 2 + 2 * new_lcnt + new_bcnt;
                    if arena.len() > usize::MAX - new_total { return Err(()); }
                    let new_addr = arena.alloc_words(new_total);
                    let new_len = arena.len();
                    assert(((new_lmask >> (nib as u16)) & 1u16) != 0u16) by (bit_vector)
                        requires nib < 16u8, new_lmask == (lmask | (1u16 << (nib as u16)));
                    let ins_lidx = mask_index_verified(new_lmask, nib);
                    arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, (new_lcnt + new_bcnt) as u64));
                    arena.write_word_mutable(new_addr + 1, (new_lmask as u64) | ((new_bmask as u64) << 16u64));
                    let mut j: usize = 0;
                    let mut src_j: usize = 0;
                    while j < new_lcnt
                        invariant
                            arena.wf(),
                            arena.freeze_watermark == old(arena).freeze_watermark,
                            arena.freeze_watermark <= new_addr,
                            new_len == arena.words@.len(),
                            new_len >= old(arena).words@.len(),
                            new_addr + new_total <= new_len,
                            node_addr + old_total_words <= new_len,
                            new_child_addr + 4 <= new_len,
                            ck_slot == new_child_addr + 2,
                            cv_slot == new_child_addr + 3,
                            old_total_words == 2 + 2 * lcnt + bcnt,
                            new_total == 2 + 2 * new_lcnt + new_bcnt,
                            new_lcnt == lcnt + 1,
                            ins_lidx < new_lcnt,
                            j <= new_lcnt,
                            src_j <= lcnt,
                            j <= ins_lidx ==> src_j == j,
                            j > ins_lidx ==> src_j == j - 1,
                            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                        decreases new_lcnt - j,
                    {
                        let dst_k = new_addr + 2 + 2 * j;
                        let dst_v = dst_k + 1;
                        if j == ins_lidx {
                            let rk = match rebase_val64(ck, ck_slot, dst_k, new_len, false) {
                                Some(r) => r, None => return Err(()),
                            };
                            let rv = match rebase_val64(cv, cv_slot, dst_v, new_len, false) {
                                Some(r) => r, None => return Err(()),
                            };
                            arena.write_word_mutable(dst_k, rk.raw);
                            arena.write_word_mutable(dst_v, rv.raw);
                        } else {
                            let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * src_j) };
                            let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * src_j + 1) };
                            let rk = match rebase_val64(ok, node_addr + 2 + 2 * src_j, dst_k, new_len, false) {
                                Some(r) => r, None => return Err(()),
                            };
                            let rv = match rebase_val64(ov, node_addr + 2 + 2 * src_j + 1, dst_v, new_len, false) {
                                Some(r) => r, None => return Err(()),
                            };
                            arena.write_word_mutable(dst_k, rk.raw);
                            arena.write_word_mutable(dst_v, rv.raw);
                            src_j = src_j + 1;
                        }
                        j = j + 1;
                    }
                    let mut b: usize = 0;
                    let mut bdst: usize = 0;
                    while b < bcnt
                        invariant
                            arena.wf(),
                            arena.freeze_watermark == old(arena).freeze_watermark,
                            arena.freeze_watermark <= new_addr,
                            new_len == arena.words@.len(),
                            new_len >= old(arena).words@.len(),
                            new_addr + new_total <= new_len,
                            node_addr + old_total_words <= new_len,
                            old_total_words == 2 + 2 * lcnt + bcnt,
                            new_total == 2 + 2 * new_lcnt + new_bcnt,
                            new_bcnt == bcnt - 1,
                            bidx < bcnt,
                            b <= bcnt,
                            bdst <= new_bcnt,
                            b <= bidx ==> bdst == b,
                            b > bidx ==> bdst == b - 1,
                            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                        decreases bcnt - b,
                    {
                        if b != bidx {
                            let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                            let target_slot = new_addr + 2 + 2 * new_lcnt + bdst;
                            let rc = match rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false) {
                                Some(r) => r, None => return Err(()),
                            };
                            arena.write_word_mutable(target_slot, rc.raw);
                            bdst = bdst + 1;
                        }
                        b = b + 1;
                    }
                    if child_is_mut {
                        let _ = arena.try_free_words(new_child_addr, 4, secure_scrub);
                    }
                    if is_mut {
                        let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
                    }
                    let _ = c_shift;
                    return Ok(Some(new_addr));
                }
                if new_child_addr == old_child_addr {
                    return Ok(Some(node_addr));
                }
                if is_mut {
                    let cref = match make_rel_ref(KIND_MAP, child_slot, new_child_addr) {
                        Some(r) => r, None => return Err(()),
                    };
                    arena.write_word_mutable(child_slot, cref.raw);
                    return Ok(Some(node_addr));
                }
                if arena.len() > usize::MAX - old_total_words { return Err(()); }
                let new_addr = arena.alloc_words(old_total_words);
                let new_len = arena.len();
                arena.write_word_mutable(new_addr, arena.read_word(node_addr));
                arena.write_word_mutable(new_addr + 1, arena.read_word(node_addr + 1));
                let mut j: usize = 0;
                while j < lcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + old_total_words <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        j <= lcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases lcnt - j,
                {
                    let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                    let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                    let rk = match rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false) {
                        Some(r) => r, None => return Err(()),
                    };
                    let rv = match rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false) {
                        Some(r) => r, None => return Err(()),
                    };
                    arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
                    arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
                    j = j + 1;
                }
                let mut b: usize = 0;
                while b < bcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + old_total_words <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        b <= bcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases bcnt - b,
                {
                    let target_slot = new_addr + 2 + 2 * lcnt + b;
                    if b == bidx {
                        let cref = match make_rel_ref(KIND_MAP, target_slot, new_child_addr) {
                            Some(r) => r, None => return Err(()),
                        };
                        arena.write_word_mutable(target_slot, cref.raw);
                    } else {
                        let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                        let rc = match rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false) {
                            Some(r) => r, None => return Err(()),
                        };
                        arena.write_word_mutable(target_slot, rc.raw);
                    }
                    b = b + 1;
                }
                Ok(Some(new_addr))
            },
            None => {
                // Child became empty! Remove branch `bidx`.
                if lcnt == 0 && bcnt == 1 {
                    if is_mut {
                        let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
                    }
                    return Ok(None);
                }
                let new_bmask = bmask ^ bit;
                let new_bcnt = bcnt - 1;
                let new_total = 2 + 2 * lcnt + new_bcnt;
                if arena.len() > usize::MAX - new_total { return Err(()); }
                let new_addr = arena.alloc_words(new_total);
                let new_len = arena.len();
                arena.write_word_mutable(new_addr, pack_header(KIND_MAP, shift, (lcnt + new_bcnt) as u64));
                arena.write_word_mutable(new_addr + 1, (lmask as u64) | ((new_bmask as u64) << 16u64));
                let mut j: usize = 0;
                while j < lcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + new_total <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        new_total == 2 + 2 * lcnt + new_bcnt,
                        j <= lcnt,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases lcnt - j,
                {
                    let ok = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j) };
                    let ov = Val64 { raw: arena.read_word(node_addr + 2 + 2 * j + 1) };
                    let rk = match rebase_val64(ok, node_addr + 2 + 2 * j, new_addr + 2 + 2 * j, new_len, false) {
                        Some(r) => r, None => return Err(()),
                    };
                    let rv = match rebase_val64(ov, node_addr + 2 + 2 * j + 1, new_addr + 2 + 2 * j + 1, new_len, false) {
                        Some(r) => r, None => return Err(()),
                    };
                    arena.write_word_mutable(new_addr + 2 + 2 * j, rk.raw);
                    arena.write_word_mutable(new_addr + 2 + 2 * j + 1, rv.raw);
                    j = j + 1;
                }
                let mut b: usize = 0;
                let mut bdst: usize = 0;
                while b < bcnt
                    invariant
                        arena.wf(),
                        arena.freeze_watermark == old(arena).freeze_watermark,
                        arena.freeze_watermark <= new_addr,
                        new_len == arena.words@.len(),
                        new_len >= old(arena).words@.len(),
                        new_addr + new_total <= new_len,
                        node_addr + old_total_words <= new_len,
                        old_total_words == 2 + 2 * lcnt + bcnt,
                        new_total == 2 + 2 * lcnt + new_bcnt,
                        new_bcnt == bcnt - 1,
                        bidx < bcnt,
                        b <= bcnt,
                        bdst <= new_bcnt,
                        b <= bidx ==> bdst == b,
                        b > bidx ==> bdst == b - 1,
                        forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                    decreases bcnt - b,
                {
                    if b != bidx {
                        let oc = Val64 { raw: arena.read_word(node_addr + 2 + 2 * lcnt + b) };
                        let target_slot = new_addr + 2 + 2 * lcnt + bdst;
                        let rc = match rebase_val64(oc, node_addr + 2 + 2 * lcnt + b, target_slot, new_len, false) {
                            Some(r) => r, None => return Err(()),
                        };
                        arena.write_word_mutable(target_slot, rc.raw);
                        bdst = bdst + 1;
                    }
                    b = b + 1;
                }
                if is_mut {
                    let _ = arena.try_free_words(node_addr, old_total_words, secure_scrub);
                }
                Ok(Some(new_addr))
            }
        }
    } else {
        Ok(Some(node_addr))
    }
}

/// Collect all `(k_slot, key, v_slot, val)` entries in a HAMT subtree (depth-bounded against cycles).
pub fn hamt_collect_entries(
    arena: &Arena,
    node_addr: usize,
    depth: usize,
    out: &mut Vec<(usize, Val64, usize, Val64)>,
) -> bool
    requires
        arena.wf(),
        depth <= 10,
    decreases 10 - depth,
{
    if depth >= 10 {
        return false;
    }
    let meta = match hamt_read_node_meta(arena, node_addr) {
        Some(m) => m,
        None => return false,
    };
    let (_, _, _, lcnt, bcnt) = meta;
    let mut i: usize = 0;
    let arena_len_init = arena.len();
    while i < lcnt
        invariant
            arena.wf(),
            arena_len_init == arena.words@.len(),
            i <= lcnt && lcnt <= 16,
            node_addr + 2 + 2 * lcnt <= arena_len_init,
        decreases lcnt - i,
    {
        let ks = node_addr + 2 + 2 * i;
        let vs = ks + 1;
        out.push((ks, Val64 { raw: arena.read_word(ks) }, vs, Val64 { raw: arena.read_word(vs) }));
        i = i + 1;
    }
    let mut b: usize = 0;
    while b < bcnt
        invariant
            arena.wf(),
            arena_len_init == arena.words@.len(),
            depth < 10,
            b <= bcnt && bcnt <= 16,
            lcnt <= 16,
            node_addr + 2 + 2 * lcnt + bcnt <= arena_len_init,
        decreases bcnt - b,
    {
        let cs = node_addr + 2 + 2 * lcnt + b;
        let cref = Val64 { raw: arena.read_word(cs) };
        match val_tag(cref) {
            ValTag::Ref44 => {
                let (ckind, crel) = decode_ref44(cref);
                if ckind != KIND_MAP { return false; }
                let caddr = match resolve_rel_addr(cs, crel, arena.len(), false) {
                    Some(a) => a,
                    None => return false,
                };
                if !hamt_collect_entries(arena, caddr, depth + 1, out) {
                    return false;
                }
            },
            _ => return false,
        }
        b = b + 1;
    }
    true
}

} // verus!
