use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::node::*;

verus! {

// ============================================================================
// 16-Way Hybrid Vector Trie (KIND_VEC) + O(1) Slice Views (KIND_SLICE_VIEW)
// ============================================================================
//
// KIND_VEC node at `node_addr`:
//   Word 0: pack_header(KIND_VEC, depth, total_len)
//           depth in 0..=7 (supports up to 16^8 = 4.29 billion elements)
//   Words 1 .. 1 + num_slots:
//     If depth == 0: `total_len` (1..=16) Val64 elements
//     If depth > 0:  `num_slots` (1..=16) Ref44(KIND_VEC) child pointers,
//                    each covering `stride = 16^depth` elements except possibly last.

pub const VEC_MAX_DEPTH: u8 = 7;
pub const VEC_PREALLOC_FLAG: u8 = 0x10;

pub open spec fn spec_pow16(depth: u8) -> u64 {
    if depth == 0 { 1u64 }
    else if depth == 1 { 16u64 }
    else if depth == 2 { 256u64 }
    else if depth == 3 { 4096u64 }
    else if depth == 4 { 65536u64 }
    else if depth == 5 { 1048576u64 }
    else if depth == 6 { 16777216u64 }
    else { 268435456u64 }
}

pub fn pow16(depth: u8) -> (p: u64)
    requires depth <= VEC_MAX_DEPTH,
    ensures
        p == spec_pow16(depth),
        p >= 1u64,
        p <= 268435456u64,
{
    if depth == 0 { 1u64 }
    else if depth == 1 { 16u64 }
    else if depth == 2 { 256u64 }
    else if depth == 3 { 4096u64 }
    else if depth == 4 { 65536u64 }
    else if depth == 5 { 1048576u64 }
    else if depth == 6 { 16777216u64 }
    else { 268435456u64 }
}

pub fn vec_read_meta_full(arena: &Arena, node_addr: usize) -> (res: Option<(u8, u64, usize, bool)>)
    requires arena.wf(),
    ensures
        match res {
            Some((depth, total_len, num_slots, prealloc)) => {
                depth <= VEC_MAX_DEPTH
                && total_len >= 1
                && total_len <= 0x0000_FFFF_FFFF_FFFFu64
                && 1 <= num_slots && num_slots <= 16
                && node_addr + 1 + num_slots <= arena.words@.len()
                && (prealloc ==> node_addr + 17 <= arena.words@.len())
                && spec_header_kind(arena.words@[node_addr as int]) == KIND_VEC
                && (spec_header_flags(arena.words@[node_addr as int]) & 0x0Fu8) == depth
                && spec_header_len(arena.words@[node_addr as int]) == total_len
                && (depth == 0 ==> num_slots as u64 == total_len)
                && (depth > 0 ==> total_len <= (num_slots as u64) * spec_pow16(depth)
                    && (num_slots as u64 - 1) * spec_pow16(depth) < total_len)
            },
            None => true,
        },
{
    let arena_len = arena.len();
    if arena_len < 2 || node_addr > arena_len - 2 {
        return None;
    }
    let hdr = arena.read_word(node_addr);
    if header_kind(hdr) != KIND_VEC {
        return None;
    }
    let raw_flags = header_flags(hdr);
    if (raw_flags & !0x17u8) != 0u8 {
        return None;
    }
    let depth = raw_flags & 0x0Fu8;
    let prealloc = (raw_flags & VEC_PREALLOC_FLAG) != 0u8;
    assert(depth <= VEC_MAX_DEPTH) by (bit_vector)
        requires (raw_flags & !0x17u8) == 0u8, depth == (raw_flags & 0x0Fu8);
    let total_len = header_len(hdr);
    assert(total_len <= 0x0000_FFFF_FFFF_FFFFu64) by (bit_vector)
        requires total_len == (hdr & 0x0000_FFFF_FFFF_FFFFu64);
    if total_len == 0 {
        return None;
    }
    let stride = pow16(depth);
    let max_cap = 16u64 * stride;
    if total_len > max_cap {
        return None;
    }
    let slots_u64 = (total_len - 1) / stride + 1;
    let num_slots = slots_u64 as usize;
    let req_slots: usize = if prealloc { 16 } else { num_slots };
    if 1 + req_slots > arena_len - node_addr {
        return None;
    }
    assert(total_len <= (num_slots as u64) * stride && (num_slots as u64 - 1) * stride < total_len) by (nonlinear_arith)
        requires
            1 <= total_len && total_len <= 16u64 * stride,
            stride >= 1u64 && stride <= 268435456u64,
            slots_u64 == ((total_len - 1) as u64 / stride) + 1,
            num_slots as u64 == slots_u64;
    Some((depth, total_len, num_slots, prealloc))
}

pub fn vec_read_meta(arena: &Arena, node_addr: usize) -> (res: Option<(u8, u64, usize)>)
    requires arena.wf(),
    ensures
        match res {
            Some((depth, total_len, num_slots)) => {
                depth <= VEC_MAX_DEPTH
                && total_len >= 1
                && total_len <= 0x0000_FFFF_FFFF_FFFFu64
                && 1 <= num_slots && num_slots <= 16
                && node_addr + 1 + num_slots <= arena.words@.len()
                && spec_header_kind(arena.words@[node_addr as int]) == KIND_VEC
                && (spec_header_flags(arena.words@[node_addr as int]) & 0x0Fu8) == depth
                && spec_header_len(arena.words@[node_addr as int]) == total_len
                && (depth == 0 ==> num_slots as u64 == total_len)
                && (depth > 0 ==> total_len <= (num_slots as u64) * spec_pow16(depth)
                    && (num_slots as u64 - 1) * spec_pow16(depth) < total_len)
            },
            None => true,
        },
{
    let (depth, total_len, num_slots, _) = vec_read_meta_full(arena, node_addr)?;
    Some((depth, total_len, num_slots))
}

pub fn vec_alloc_single(
    arena: &mut Arena,
    val_base: usize,
    val: Val64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        old(arena).words@.len() + 17 <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => final(arena).freeze_watermark <= addr && addr + 17 <= final(arena).words@.len(),
            None => true,
        },
{
    let addr = arena.alloc_words(17);
    let arena_len = arena.len();
    let rv = if val_tag(val) == ValTag::Ref44 {
        if val_base >= arena_len {
            let _ = arena.try_free_words(addr, 17, false);
            return None;
        }
        match rebase_val64(val, val_base, addr + 1, arena_len, false) {
            Some(r) => r,
            None => {
                let _ = arena.try_free_words(addr, 17, false);
                return None;
            }
        }
    } else { val };
    arena.write_word_mutable(addr, pack_header(KIND_VEC, VEC_PREALLOC_FLAG, 1u64));
    arena.write_word_mutable(addr + 1, rv.raw);
    Some(addr)
}

pub fn vec_get(
    arena: &Arena,
    start_addr: usize,
    index: u64,
) -> (res: Option<(usize, Val64)>)
    requires
        arena.wf(),
    ensures
        match res {
            Some((slot_addr, v)) => slot_addr < arena.words@.len() && arena.words@[slot_addr as int] == v.raw,
            None => true,
        },
{
    let mut cur_addr = start_addr;
    let mut cur_idx = index;
    let mut steps: usize = 0;
    while steps < 8
        invariant
            arena.wf(),
            steps <= 8,
        decreases 8 - steps,
    {
        let (depth, total_len, num_slots) = match vec_read_meta(arena, cur_addr) {
            Some(m) => m,
            None => return None,
        };
        if cur_idx >= total_len {
            return None;
        }
        let arena_len = arena.len();
        assert(cur_addr + 1 + num_slots <= arena_len);
        if depth == 0 {
            let slot_addr = cur_addr + 1 + (cur_idx as usize);
            let v = Val64 { raw: arena.read_word(slot_addr) };
            return Some((slot_addr, v));
        }
        let stride = pow16(depth);
        let child_idx = (cur_idx / stride) as usize;
        if child_idx >= num_slots {
            return None;
        }
        let child_slot = cur_addr + 1 + child_idx;
        let child_ref = Val64 { raw: arena.read_word(child_slot) };
        match val_tag(child_ref) {
            ValTag::Ref44 => {
                let (ckind, crel) = decode_ref44(child_ref);
                if ckind != KIND_VEC { return None; }
                let next_addr = match resolve_rel_addr(child_slot, crel, arena_len, false) {
                    Some(a) => a,
                    None => return None,
                };
                cur_addr = next_addr;
                cur_idx = cur_idx % stride;
            },
            _ => return None,
        }
        steps = steps + 1;
    }
    None
}

/// Hybrid Vector Set (`vec_set`):
/// - When `node_addr >= freeze_watermark`: O(1) in-place slot overwrite at the leaf!
/// - When `node_addr < freeze_watermark`: CoW path-copying!
pub fn vec_set(
    arena: &mut Arena,
    node_addr: usize,
    index: u64,
    val_base: usize,
    val: Val64,
    expected_depth: u8,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        expected_depth <= VEC_MAX_DEPTH,
        old(arena).words@.len() <= usize::MAX - 256,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(out_addr) => out_addr < final(arena).words@.len(),
            None => true,
        },
    decreases expected_depth,
{
    let (depth, total_len, num_slots) = match vec_read_meta(arena, node_addr) {
        Some(m) => m,
        None => return None,
    };
    if depth != expected_depth || index >= total_len {
        return None;
    }
    let is_mut = arena.is_mutable_addr(node_addr);
    let node_words = 1 + num_slots;

    if depth == 0 {
        let slot_offset = 1 + (index as usize);
        if is_mut {
            let slot_addr = node_addr + slot_offset;
            let arena_len = arena.len();
            let rv = if val_tag(val) == ValTag::Ref44 {
                if val_base >= arena_len { return None; }
                rebase_val64(val, val_base, slot_addr, arena_len, false)?
            } else { val };
            arena.write_word_mutable(slot_addr, rv.raw);
            return Some(node_addr);
        }
        if arena.len() > usize::MAX - node_words { return None; }
        let new_addr = arena.alloc_words(node_words);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_VEC, 0u8, total_len));
        let mut i: usize = 0;
        while i < num_slots
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                new_len >= old(arena).words@.len(),
                new_addr + node_words <= new_len,
                node_addr + node_words <= new_len,
                node_words == 1 + num_slots,
                i <= num_slots,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases num_slots - i,
        {
            let target_slot = new_addr + 1 + i;
            if i == (index as usize) {
                let rv = if val_tag(val) == ValTag::Ref44 {
                    if val_base >= new_len { return None; }
                    rebase_val64(val, val_base, target_slot, new_len, false)?
                } else { val };
                arena.write_word_mutable(target_slot, rv.raw);
            } else {
                let ov = Val64 { raw: arena.read_word(node_addr + 1 + i) };
                let rv = rebase_val64(ov, node_addr + 1 + i, target_slot, new_len, false)?;
                arena.write_word_mutable(target_slot, rv.raw);
            }
            i = i + 1;
        }
        return Some(new_addr);
    }

    let stride = pow16(depth);
    let child_idx = (index / stride) as usize;
    if child_idx >= num_slots { return None; }
    let child_slot = node_addr + 1 + child_idx;
    let child_ref = Val64 { raw: arena.read_word(child_slot) };
    let (ckind, crel) = match val_tag(child_ref) {
        ValTag::Ref44 => decode_ref44(child_ref),
        _ => return None,
    };
    if ckind != KIND_VEC { return None; }
    let old_child_addr = resolve_rel_addr(child_slot, crel, arena.len(), false)?;
    let new_child_addr = vec_set(arena, old_child_addr, index % stride, val_base, val, depth - 1)?;
    if new_child_addr == old_child_addr {
        return Some(node_addr);
    }
    if is_mut {
        let cref = make_rel_ref(KIND_VEC, child_slot, new_child_addr)?;
        arena.write_word_mutable(child_slot, cref.raw);
        return Some(node_addr);
    }
    if arena.len() > usize::MAX - node_words { return None; }
    let new_addr = arena.alloc_words(node_words);
    let new_len = arena.len();
    arena.write_word_mutable(new_addr, pack_header(KIND_VEC, depth, total_len));
    let mut i: usize = 0;
    while i < num_slots
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= new_addr,
            new_len == arena.words@.len(),
            new_len >= old(arena).words@.len(),
            new_addr + node_words <= new_len,
            node_addr + node_words <= new_len,
            node_words == 1 + num_slots,
            i <= num_slots,
            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
        decreases num_slots - i,
    {
        let target_slot = new_addr + 1 + i;
        if i == child_idx {
            let cref = make_rel_ref(KIND_VEC, target_slot, new_child_addr)?;
            arena.write_word_mutable(target_slot, cref.raw);
        } else {
            let oc = Val64 { raw: arena.read_word(node_addr + 1 + i) };
            let rc = rebase_val64(oc, node_addr + 1 + i, target_slot, new_len, false)?;
            arena.write_word_mutable(target_slot, rc.raw);
        }
        i = i + 1;
    }
    Some(new_addr)
}

/// Build a single-element spine of `depth` down to leaf `(val_base, val)`.
fn vec_alloc_spine(
    arena: &mut Arena,
    depth: u8,
    val_base: usize,
    val: Val64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        depth <= VEC_MAX_DEPTH,
        old(arena).words@.len() <= usize::MAX - 200,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => final(arena).freeze_watermark <= addr && addr < final(arena).words@.len(),
            None => true,
        },
    decreases depth,
{
    if depth == 0 {
        return vec_alloc_single(arena, val_base, val);
    }
    let child_addr = vec_alloc_spine(arena, depth - 1, val_base, val)?;
    if arena.len() > usize::MAX - 17 { return None; }
    let addr = arena.alloc_words(17);
    let arena_len = arena.len();
    assert(addr + 17 <= arena_len);
    let cref = make_rel_ref(KIND_VEC, addr + 1, child_addr)?;
    arena.write_word_mutable(addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, 1u64));
    arena.write_word_mutable(addr + 1, cref.raw);
    Some(addr)
}

/// Internal recursive push assuming `total_len < 16 * pow16(depth)`.
fn vec_push_nonfull(
    arena: &mut Arena,
    node_addr: usize,
    val_base: usize,
    val: Val64,
    expected_depth: u8,
    secure_scrub: bool,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        expected_depth <= VEC_MAX_DEPTH,
        old(arena).words@.len() <= usize::MAX - 256,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => addr < final(arena).words@.len(),
            None => true,
        },
    decreases expected_depth,
{
    let (depth, total_len, num_slots, prealloc) = match vec_read_meta_full(arena, node_addr) {
        Some(m) => m,
        None => return None,
    };
    if depth != expected_depth { return None; }
    let stride = pow16(depth);
    let max_cap = 16u64 * stride;
    if total_len >= max_cap { return None; }
    let is_mut = arena.is_mutable_addr(node_addr);
    let old_words = 1 + num_slots;

    if depth == 0 {
        if is_mut && prealloc {
            if num_slots >= 16 { return None; }
            let target_slot = node_addr + 1 + num_slots;
            let arena_len = arena.len();
            let rv_new = if val_tag(val) == ValTag::Ref44 {
                if val_base >= arena_len { return None; }
                rebase_val64(val, val_base, target_slot, arena_len, false)?
            } else { val };
            arena.write_word_mutable(node_addr, pack_header(KIND_VEC, VEC_PREALLOC_FLAG, total_len + 1));
            arena.write_word_mutable(target_slot, rv_new.raw);
            return Some(node_addr);
        }
        let new_slots = num_slots + 1;
        if new_slots > 16 { return None; }
        if arena.len() > usize::MAX - 17 { return None; }
        let new_addr = arena.alloc_words(17);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_VEC, VEC_PREALLOC_FLAG, total_len + 1));
        let mut i: usize = 0;
        while i < num_slots
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                new_len >= old(arena).words@.len(),
                new_addr + 17 <= new_len,
                node_addr + old_words <= new_len,
                old_words == 1 + num_slots,
                num_slots < 16,
                i <= num_slots,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases num_slots - i,
        {
            let ov = Val64 { raw: arena.read_word(node_addr + 1 + i) };
            let rv = rebase_val64(ov, node_addr + 1 + i, new_addr + 1 + i, new_len, false)?;
            arena.write_word_mutable(new_addr + 1 + i, rv.raw);
            i = i + 1;
        }
        let target_slot = new_addr + 1 + num_slots;
        let rv_new = if val_tag(val) == ValTag::Ref44 {
            if val_base >= new_len { return None; }
            rebase_val64(val, val_base, target_slot, new_len, false)?
        } else { val };
        arena.write_word_mutable(target_slot, rv_new.raw);
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_words, secure_scrub);
        }
        return Some(new_addr);
    }

    let need_new_child = (total_len % stride) == 0;
    if need_new_child {
        if num_slots >= 16 { return None; }
        let new_child_addr = vec_alloc_spine(arena, depth - 1, val_base, val)?;
        if is_mut && prealloc {
            let target_slot = node_addr + 1 + num_slots;
            let cref = make_rel_ref(KIND_VEC, target_slot, new_child_addr)?;
            arena.write_word_mutable(node_addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, total_len + 1));
            arena.write_word_mutable(target_slot, cref.raw);
            return Some(node_addr);
        }
        if arena.len() > usize::MAX - 17 { return None; }
        let new_addr = arena.alloc_words(17);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, total_len + 1));
        let mut i: usize = 0;
        while i < num_slots
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                new_len >= old(arena).words@.len(),
                new_addr + 17 <= new_len,
                node_addr + old_words <= new_len,
                old_words == 1 + num_slots,
                num_slots < 16,
                i <= num_slots,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases num_slots - i,
        {
            let oc = Val64 { raw: arena.read_word(node_addr + 1 + i) };
            let rc = rebase_val64(oc, node_addr + 1 + i, new_addr + 1 + i, new_len, false)?;
            arena.write_word_mutable(new_addr + 1 + i, rc.raw);
            i = i + 1;
        }
        let cref = make_rel_ref(KIND_VEC, new_addr + 1 + num_slots, new_child_addr)?;
        arena.write_word_mutable(new_addr + 1 + num_slots, cref.raw);
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_words, secure_scrub);
        }
        return Some(new_addr);
    }

    // Push into last child
    let last_idx = num_slots - 1;
    let last_slot = node_addr + 1 + last_idx;
    let last_ref = Val64 { raw: arena.read_word(last_slot) };
    let (ckind, crel) = match val_tag(last_ref) {
        ValTag::Ref44 => decode_ref44(last_ref),
        _ => return None,
    };
    if ckind != KIND_VEC { return None; }
    let old_child_addr = resolve_rel_addr(last_slot, crel, arena.len(), false)?;
    let new_child_addr = vec_push_nonfull(arena, old_child_addr, val_base, val, depth - 1, secure_scrub)?;
    if is_mut {
        let cref = make_rel_ref(KIND_VEC, last_slot, new_child_addr)?;
        let out_flags = if prealloc { depth | VEC_PREALLOC_FLAG } else { depth };
        arena.write_word_mutable(node_addr, pack_header(KIND_VEC, out_flags, total_len + 1));
        arena.write_word_mutable(last_slot, cref.raw);
        return Some(node_addr);
    }
    if arena.len() > usize::MAX - 17 { return None; }
    let new_addr = arena.alloc_words(17);
    let new_len = arena.len();
    arena.write_word_mutable(new_addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, total_len + 1));
    let mut i: usize = 0;
    while i < num_slots
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= new_addr,
            new_len == arena.words@.len(),
            new_len >= old(arena).words@.len(),
            new_addr + 17 <= new_len,
            node_addr + old_words <= new_len,
            old_words == 1 + num_slots,
            num_slots <= 16,
            i <= num_slots,
            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
        decreases num_slots - i,
    {
        let target_slot = new_addr + 1 + i;
        if i == last_idx {
            let cref = make_rel_ref(KIND_VEC, target_slot, new_child_addr)?;
            arena.write_word_mutable(target_slot, cref.raw);
        } else {
            let oc = Val64 { raw: arena.read_word(node_addr + 1 + i) };
            let rc = rebase_val64(oc, node_addr + 1 + i, target_slot, new_len, false)?;
            arena.write_word_mutable(target_slot, rc.raw);
        }
        i = i + 1;
    }
    Some(new_addr)
}

/// Top-level Vector Push (handles root depth growth automatically).
pub fn vec_push(
    arena: &mut Arena,
    root_addr: usize,
    val_base: usize,
    val: Val64,
    secure_scrub: bool,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        old(arena).words@.len() <= usize::MAX - 512,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => addr < final(arena).words@.len(),
            None => true,
        },
{
    let (depth, total_len, _) = match vec_read_meta(arena, root_addr) {
        Some(m) => m,
        None => return None,
    };
    let max_cap = 16u64 * pow16(depth);
    if total_len < max_cap {
        return vec_push_nonfull(arena, root_addr, val_base, val, depth, secure_scrub);
    }
    if depth >= VEC_MAX_DEPTH {
        return None;
    }
    // Root is full: allocate a new spine of `depth` for the new element, and new root at `depth + 1`
    let right_child = vec_alloc_spine(arena, depth, val_base, val)?;
    if arena.len() > usize::MAX - 17 { return None; }
    let new_root = arena.alloc_words(17);
    let arena_len = arena.len();
    assert(new_root + 17 <= arena_len);
    let left_ref = make_rel_ref(KIND_VEC, new_root + 1, root_addr)?;
    let right_ref = make_rel_ref(KIND_VEC, new_root + 2, right_child)?;
    arena.write_word_mutable(new_root, pack_header(KIND_VEC, (depth + 1) | VEC_PREALLOC_FLAG, total_len + 1));
    arena.write_word_mutable(new_root + 1, left_ref.raw);
    arena.write_word_mutable(new_root + 2, right_ref.raw);
    Some(new_root)
}

/// Hybrid Vector Pop: pops last element, returning `Ok(None)` if vector becomes empty.
pub fn vec_pop(
    arena: &mut Arena,
    node_addr: usize,
    expected_depth: u8,
    secure_scrub: bool,
) -> (res: Result<Option<usize>, ()>)
    requires
        old(arena).wf(),
        expected_depth <= VEC_MAX_DEPTH,
        old(arena).words@.len() <= usize::MAX - 256,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Ok(Some(addr)) => addr < final(arena).words@.len(),
            _ => true,
        },
    decreases expected_depth,
{
    let (depth, total_len, num_slots, prealloc) = match vec_read_meta_full(arena, node_addr) {
        Some(m) => m,
        None => return Err(()),
    };
    if depth != expected_depth { return Err(()); }
    let is_mut = arena.is_mutable_addr(node_addr);
    let old_alloc_words: usize = if prealloc { 17 } else { 1 + num_slots };

    if total_len <= 1 {
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_alloc_words, secure_scrub);
        }
        return Ok(None);
    }

    if depth == 0 {
        if is_mut && prealloc {
            if secure_scrub {
                arena.write_word_mutable(node_addr + num_slots, 0u64);
            }
            arena.write_word_mutable(node_addr, pack_header(KIND_VEC, VEC_PREALLOC_FLAG, total_len - 1));
            return Ok(Some(node_addr));
        }
        let new_slots = num_slots - 1;
        let new_words = 1 + new_slots;
        if arena.len() > usize::MAX - new_words { return Err(()); }
        let new_addr = arena.alloc_words(new_words);
        let new_len = arena.len();
        arena.write_word_mutable(new_addr, pack_header(KIND_VEC, 0u8, total_len - 1));
        let mut i: usize = 0;
        while i < new_slots
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= new_addr,
                new_len == arena.words@.len(),
                new_len >= old(arena).words@.len(),
                new_addr + new_words <= new_len,
                node_addr + 1 + num_slots <= new_len,
                new_words == 1 + new_slots,
                new_slots == num_slots - 1,
                i <= new_slots,
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases new_slots - i,
        {
            let ov = Val64 { raw: arena.read_word(node_addr + 1 + i) };
            let rv = match rebase_val64(ov, node_addr + 1 + i, new_addr + 1 + i, new_len, false) {
                Some(r) => r, None => return Err(()),
            };
            arena.write_word_mutable(new_addr + 1 + i, rv.raw);
            i = i + 1;
        }
        if is_mut {
            let _ = arena.try_free_words(node_addr, old_alloc_words, secure_scrub);
        }
        return Ok(Some(new_addr));
    }

    let last_idx = num_slots - 1;
    let last_slot = node_addr + 1 + last_idx;
    let last_ref = Val64 { raw: arena.read_word(last_slot) };
    let (ckind, crel) = match val_tag(last_ref) {
        ValTag::Ref44 => decode_ref44(last_ref),
        _ => return Err(()),
    };
    if ckind != KIND_VEC { return Err(()); }
    let old_child_addr = match resolve_rel_addr(last_slot, crel, arena.len(), false) {
        Some(a) => a, None => return Err(()),
    };
    let sub_res = vec_pop(arena, old_child_addr, depth - 1, secure_scrub)?;
    let out_flags = if prealloc { depth | VEC_PREALLOC_FLAG } else { depth };
    match sub_res {
        Some(new_child_addr) => {
            if is_mut {
                let cref = match make_rel_ref(KIND_VEC, last_slot, new_child_addr) {
                    Some(r) => r, None => return Err(()),
                };
                arena.write_word_mutable(node_addr, pack_header(KIND_VEC, out_flags, total_len - 1));
                arena.write_word_mutable(last_slot, cref.raw);
                return Ok(Some(node_addr));
            }
            let old_words = 1 + num_slots;
            if arena.len() > usize::MAX - old_words { return Err(()); }
            let new_addr = arena.alloc_words(old_words);
            let new_len = arena.len();
            arena.write_word_mutable(new_addr, pack_header(KIND_VEC, depth, total_len - 1));
            let mut i: usize = 0;
            while i < num_slots
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                    new_len >= old(arena).words@.len(),
                    new_addr + old_words <= new_len,
                    node_addr + old_words <= new_len,
                    old_words == 1 + num_slots,
                    i <= num_slots,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases num_slots - i,
            {
                let target_slot = new_addr + 1 + i;
                if i == last_idx {
                    let cref = match make_rel_ref(KIND_VEC, target_slot, new_child_addr) {
                        Some(r) => r, None => return Err(()),
                    };
                    arena.write_word_mutable(target_slot, cref.raw);
                } else {
                    let oc = Val64 { raw: arena.read_word(node_addr + 1 + i) };
                    let rc = match rebase_val64(oc, node_addr + 1 + i, target_slot, new_len, false) {
                        Some(r) => r, None => return Err(()),
                    };
                    arena.write_word_mutable(target_slot, rc.raw);
                }
                i = i + 1;
            }
            Ok(Some(new_addr))
        },
        None => {
            if num_slots <= 1 {
                if is_mut {
                    let _ = arena.try_free_words(node_addr, old_alloc_words, secure_scrub);
                }
                return Ok(None);
            }
            if is_mut && prealloc {
                if secure_scrub {
                    arena.write_word_mutable(node_addr + num_slots, 0u64);
                }
                arena.write_word_mutable(node_addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, total_len - 1));
                return Ok(Some(node_addr));
            }
            let new_slots = num_slots - 1;
            let new_words = 1 + new_slots;
            if arena.len() > usize::MAX - new_words { return Err(()); }
            let new_addr = arena.alloc_words(new_words);
            let new_len = arena.len();
            arena.write_word_mutable(new_addr, pack_header(KIND_VEC, depth, total_len - 1));
            let mut i: usize = 0;
            while i < new_slots
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= new_addr,
                    new_len == arena.words@.len(),
                    new_len >= old(arena).words@.len(),
                    new_addr + new_words <= new_len,
                    node_addr + 1 + num_slots <= new_len,
                    new_words == 1 + new_slots,
                    new_slots == num_slots - 1,
                    i <= new_slots,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases new_slots - i,
            {
                let oc = Val64 { raw: arena.read_word(node_addr + 1 + i) };
                let rc = match rebase_val64(oc, node_addr + 1 + i, new_addr + 1 + i, new_len, false) {
                    Some(r) => r, None => return Err(()),
                };
                arena.write_word_mutable(new_addr + 1 + i, rc.raw);
                i = i + 1;
            }
            if is_mut {
                let _ = arena.try_free_words(node_addr, old_alloc_words, secure_scrub);
            }
            Ok(Some(new_addr))
        }
    }
}

/// Bulk bottom-up 16-way vector builder from a non-empty slice of `(slot_base, Val64)`.
/// Allocates 17-word pre-sized transient nodes on the rightmost partial node at each level
/// (and 17 words on all full nodes), so subsequent `vec_push` / `vec_pop` calls are O(1) in-place.
pub fn vec_from_slice(
    arena: &mut Arena,
    items: &[(usize, Val64)],
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        items@.len() >= 1 && items@.len() <= 1048576,
        old(arena).words@.len() <= usize::MAX / 2,
        forall |k: int| 0 <= k < items@.len() ==> (
            (spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0)
            && (spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < old(arena).words@.len())
        ),
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => addr < final(arena).words@.len(),
            None => true,
        },
{
    let n = items.len();
    let mut cur_nodes: Vec<(usize, u64)> = Vec::with_capacity((n + 15) / 16);
    let mut start: usize = 0;
    while start < n
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.words@.len() >= old(arena).words@.len(),
            n == items@.len() && n >= 1 && n <= 1048576,
            start <= n,
            start > 0 ==> cur_nodes@.len() >= 1,
            forall |k: int| 0 <= k < items@.len() ==> (
                (spec_val_tag(items@[k].1.raw) != ValTag::Ref44 ==> items@[k].0 == 0)
                && (spec_val_tag(items@[k].1.raw) == ValTag::Ref44 ==> items@[k].0 < old(arena).words@.len())
            ),
            forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < arena.words@.len(),
            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
        decreases n - start,
    {
        let rem = n - start;
        let chunk: usize = if rem > 16 { 16 } else { rem };
        if arena.len() > usize::MAX - 17 { return None; }
        let addr = arena.alloc_words(17);
        let arena_len = arena.len();
        arena.write_word_mutable(addr, pack_header(KIND_VEC, VEC_PREALLOC_FLAG, chunk as u64));
        let mut k: usize = 0;
        while k < chunk
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.freeze_watermark <= addr,
                arena_len == arena.words@.len(),
                arena_len >= old(arena).words@.len(),
                addr + 17 <= arena_len,
                start + chunk <= n && n == items@.len(),
                chunk <= 16,
                k <= chunk,
                forall |m: int| 0 <= m < items@.len() ==> (
                    (spec_val_tag(items@[m].1.raw) != ValTag::Ref44 ==> items@[m].0 == 0)
                    && (spec_val_tag(items@[m].1.raw) == ValTag::Ref44 ==> items@[m].0 < arena_len)
                ),
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases chunk - k,
        {
            let (eb, ev) = items[start + k];
            let slot = addr + 1 + k;
            let rv = if val_tag(ev) == ValTag::Ref44 { rebase_val64(ev, eb, slot, arena_len, false)? } else { ev };
            arena.write_word_mutable(slot, rv.raw);
            k = k + 1;
        }
        cur_nodes.push((addr, chunk as u64));
        start = start + chunk;
    }

    let mut depth: u8 = 1u8;
    while cur_nodes.len() > 1
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.words@.len() >= old(arena).words@.len(),
            cur_nodes@.len() >= 1,
            depth >= 1u8,
            forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < arena.words@.len(),
            forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
        decreases cur_nodes@.len(),
    {
        if depth > VEC_MAX_DEPTH {
            return None;
        }
        let cn = cur_nodes.len();
        let mut next_nodes: Vec<(usize, u64)> = Vec::with_capacity(cn / 16 + 1);
        let mut s: usize = 0;
        while s < cn
            invariant
                arena.wf(),
                arena.freeze_watermark == old(arena).freeze_watermark,
                arena.words@.len() >= old(arena).words@.len(),
                cn == cur_nodes@.len() && cn > 1,
                s <= cn,
                s == 0 ==> next_nodes@.len() == 0,
                s > 0 ==> next_nodes@.len() >= 1,
                s < cn ==> next_nodes@.len() * 16 == s,
                s == cn ==> (next_nodes@.len() - 1) * 16 < cn,
                forall |k: int| 0 <= k < cur_nodes@.len() ==> cur_nodes@[k].0 < arena.words@.len(),
                forall |k: int| 0 <= k < next_nodes@.len() ==> next_nodes@[k].0 < arena.words@.len(),
                forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
            decreases cn - s,
        {
            let rem = cn - s;
            let chunk: usize = if rem > 16 { 16 } else { rem };
            let mut total_cnt: u64 = 0u64;
            let mut c: usize = 0;
            while c < chunk
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.words@.len() >= old(arena).words@.len(),
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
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
            if arena.len() > usize::MAX - 17 { return None; }
            let addr = arena.alloc_words(17);
            let arena_len = arena.len();
            arena.write_word_mutable(addr, pack_header(KIND_VEC, depth | VEC_PREALLOC_FLAG, total_cnt));
            let mut k: usize = 0;
            while k < chunk
                invariant
                    arena.wf(),
                    arena.freeze_watermark == old(arena).freeze_watermark,
                    arena.freeze_watermark <= addr,
                    arena_len == arena.words@.len(),
                    arena_len >= old(arena).words@.len(),
                    addr + 17 <= arena_len,
                    s + chunk <= cn && cn == cur_nodes@.len(),
                    chunk <= 16,
                    k <= chunk,
                    forall |m: int| 0 <= m < cur_nodes@.len() ==> cur_nodes@[m].0 < arena_len,
                    forall |z: int| 0 <= z < old(arena).freeze_watermark ==> arena.words@[z] == old(arena).words@[z],
                decreases chunk - k,
            {
                let slot = addr + 1 + k;
                let cref = make_rel_ref(KIND_VEC, slot, cur_nodes[s + k].0)?;
                arena.write_word_mutable(slot, cref.raw);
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
    Some(cur_nodes[0].0)
}

// ============================================================================
// O(1) Zero-Copy SliceView (KIND_SLICE_VIEW) over Vec / Str / Bin
// ============================================================================
//
// Word 0: pack_header(KIND_SLICE_VIEW, subkind, slice_len)
// Word 1: Ref44(subkind, backing_addr)
// Word 2: start_offset (u64)

pub fn alloc_slice_view(
    arena: &mut Arena,
    subkind: u8,
    backing_addr: usize,
    backing_len: u64,
    start: u64,
    slice_len: u64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        subkind == KIND_VEC || subkind == KIND_STR || subkind == KIND_BIN,
        backing_addr < old(arena).words@.len(),
        slice_len <= 0x0000_FFFF_FFFF_FFFFu64,
        old(arena).words@.len() + 3 <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => {
                addr + 3 <= final(arena).words@.len()
                && start <= backing_len
                && slice_len <= backing_len - start
            },
            None => true,
        },
{
    if start > backing_len || slice_len > backing_len - start {
        return None;
    }
    let addr = arena.alloc_words(3);
    let arena_len = arena.len();
    assert(addr + 3 <= arena_len);
    let bref = match make_rel_ref(subkind, addr + 1, backing_addr) {
        Some(r) => r,
        None => {
            let _ = arena.try_free_words(addr, 3, false);
            return None;
        }
    };
    arena.write_word_mutable(addr, pack_header(KIND_SLICE_VIEW, subkind, slice_len));
    arena.write_word_mutable(addr + 1, bref.raw);
    arena.write_word_mutable(addr + 2, start);
    Some(addr)
}

pub fn slice_view_read_meta(arena: &Arena, slice_addr: usize) -> (res: Option<(u8, usize, u64, u64)>)
    requires arena.wf(),
    ensures
        match res {
            Some((subkind, backing_addr, start, slice_len)) => {
                backing_addr < arena.words@.len()
                && slice_len <= 0x0000_FFFF_FFFF_FFFFu64
                && (subkind == KIND_VEC || subkind == KIND_STR || subkind == KIND_BIN)
            },
            None => true,
        },
{
    let arena_len = arena.len();
    if arena_len < 3 || slice_addr > arena_len - 3 {
        return None;
    }
    let hdr = arena.read_word(slice_addr);
    if header_kind(hdr) != KIND_SLICE_VIEW {
        return None;
    }
    let subkind = header_flags(hdr);
    if subkind != KIND_VEC && subkind != KIND_STR && subkind != KIND_BIN {
        return None;
    }
    let slice_len = header_len(hdr);
    assert(slice_len <= 0x0000_FFFF_FFFF_FFFFu64) by (bit_vector)
        requires slice_len == (hdr & 0x0000_FFFF_FFFF_FFFFu64);
    let bref = Val64 { raw: arena.read_word(slice_addr + 1) };
    let (bkind, brel) = match val_tag(bref) {
        ValTag::Ref44 => decode_ref44(bref),
        _ => return None,
    };
    if bkind != subkind { return None; }
    let backing_addr = resolve_rel_addr(slice_addr + 1, brel, arena_len, false)?;
    let start = arena.read_word(slice_addr + 2);
    Some((subkind, backing_addr, start, slice_len))
}

pub fn slice_view_get_vec(arena: &Arena, slice_addr: usize, idx: u64) -> (res: Option<(usize, Val64)>)
    requires arena.wf(),
    ensures
        match res {
            Some((slot_addr, v)) => slot_addr < arena.words@.len() && arena.words@[slot_addr as int] == v.raw,
            None => true,
        },
{
    let (subkind, backing_addr, start, slice_len) = slice_view_read_meta(arena, slice_addr)?;
    if subkind != KIND_VEC || idx >= slice_len || start > u64::MAX - idx {
        return None;
    }
    vec_get(arena, backing_addr, start + idx)
}

/// O(1) Sub-slice: flattens directly onto `backing_addr` without pointer chaining!
pub fn slice_view_subslice(
    arena: &mut Arena,
    slice_addr: usize,
    sub_start: u64,
    sub_len: u64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        old(arena).words@.len() + 3 <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(addr) => addr + 3 <= final(arena).words@.len(),
            None => true,
        },
{
    let (subkind, backing_addr, start, slice_len) = slice_view_read_meta(arena, slice_addr)?;
    if sub_start > slice_len || sub_len > slice_len - sub_start || start > u64::MAX - sub_start {
        return None;
    }
    let new_start = start + sub_start;
    if new_start > u64::MAX - sub_len {
        return None;
    }
    alloc_slice_view(arena, subkind, backing_addr, new_start + sub_len, new_start, sub_len)
}

} // verus!
