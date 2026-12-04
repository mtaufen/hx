use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::node::*;

verus! {

// ============================================================================
// Symbol Table & Canonical Sorted Shapes for Records & Variants
// ============================================================================

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall |k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

pub struct SymbolTable {
    pub symbols: Vec<Vec<u8>>,
}

impl SymbolTable {
    pub open spec fn wf(&self) -> bool {
        self.symbols@.len() <= 0xFFFF_FFFFnat
        && forall |i: int, j: int|
            0 <= i < self.symbols@.len() && 0 <= j < self.symbols@.len() && i != j
            ==> self.symbols@[i]@ != self.symbols@[j]@
    }

    pub fn new() -> (t: Self)
        ensures
            t.wf(),
            t.symbols@.len() == 0,
    {
        SymbolTable { symbols: Vec::new() }
    }

    pub fn lookup(&self, name: &[u8]) -> (res: Option<u32>)
        requires
            self.wf(),
        ensures
            match res {
                Some(id) => (id as int) < self.symbols@.len() && self.symbols@[id as int]@ == name@,
                None => forall |i: int| 0 <= i < self.symbols@.len() ==> self.symbols@[i]@ != name@,
            },
    {
        let n = self.symbols.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.symbols@.len(),
                i <= n,
                forall |k: int| 0 <= k < i ==> self.symbols@[k]@ != name@,
            decreases n - i,
        {
            if bytes_eq(self.symbols[i].as_slice(), name) {
                return Some(i as u32);
            }
            i = i + 1;
        }
        None
    }

    pub fn intern(&mut self, name: &[u8]) -> (res: Option<u32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            match res {
                Some(id) => {
                    (id as int) < final(self).symbols@.len()
                    && final(self).symbols@[id as int]@ == name@
                },
                None => final(self).symbols@ == old(self).symbols@,
            },
    {
        match self.lookup(name) {
            Some(id) => Some(id),
            None => {
                if self.symbols.len() >= 0xFFFF_FFFFusize {
                    return None;
                }
                let id = self.symbols.len() as u32;
                let mut copy: Vec<u8> = Vec::with_capacity(name.len());
                let mut k: usize = 0;
                while k < name.len()
                    invariant
                        k <= name@.len(),
                        copy@.len() == k,
                        forall |j: int| 0 <= j < k ==> copy@[j] == name@[j],
                    decreases name@.len() - k,
                {
                    copy.push(name[k]);
                    k = k + 1;
                }
                assert(copy@ =~= name@);
                self.symbols.push(copy);
                Some(id)
            }
        }
    }

    pub fn get_name(&self, id: u32) -> (res: Option<&[u8]>)
        requires self.wf(),
        ensures
            match res {
                Some(s) => (id as int) < self.symbols@.len() && s@ == self.symbols@[id as int]@,
                None => (id as int) >= self.symbols@.len(),
            },
    {
        if (id as usize) < self.symbols.len() {
            Some(self.symbols[id as usize].as_slice())
        } else {
            None
        }
    }
}

// ---- Canonical Sorted Shape Operations ----

pub open spec fn spec_is_strictly_sorted_u32(s: Seq<u32>) -> bool {
    forall |i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

pub open spec fn spec_shape_matches_arena(arena: &Arena, shape_addr: usize, sym_ids: Seq<u32>) -> bool {
    shape_addr + 2 + sym_ids.len() <= arena.words@.len()
    && spec_header_kind(arena.words@[shape_addr as int]) == KIND_SHAPE
    && spec_header_len(arena.words@[shape_addr as int]) == sym_ids.len() as u64
    && (forall |i: int| 0 <= i < sym_ids.len() ==> arena.words@[shape_addr + 2 + i] == sym_ids[i] as u64)
}

/// Binary search for `target_sym` in an Arena `KIND_SHAPE` node.
/// Precondition: the shape's symbol IDs in `[shape_addr + 2 .. shape_addr + 2 + count)` are strictly sorted.
pub fn shape_find_slot(
    arena: &Arena,
    shape_addr: usize,
    count: usize,
    target_sym: u32,
) -> (res: Option<usize>)
    requires
        arena.wf(),
        shape_addr + 2 + count <= arena.words@.len(),
        forall |i: int, j: int|
            0 <= i < j < count as int
            ==> #[trigger] arena.words@[shape_addr + 2 + i] < #[trigger] arena.words@[shape_addr + 2 + j],
    ensures
        match res {
            Some(slot) => slot < count && arena.words@[shape_addr + 2 + slot as int] == target_sym as u64,
            None => forall |i: int| 0 <= i < count as int ==> #[trigger] arena.words@[shape_addr + 2 + i] != target_sym as u64,
        },
{
    let mut lo: usize = 0;
    let mut hi: usize = count;
    let target = target_sym as u64;
    let arena_total = arena.len();
    while lo < hi
        invariant
            arena.wf(),
            lo <= hi <= count,
            target == target_sym as u64,
            arena_total == arena.words@.len(),
            shape_addr + 2 + count <= arena_total,
            forall |i: int, j: int|
                0 <= i < j < count as int
                ==> #[trigger] arena.words@[shape_addr + 2 + i] < #[trigger] arena.words@[shape_addr + 2 + j],
            forall |i: int| 0 <= i < lo as int ==> #[trigger] arena.words@[shape_addr + 2 + i] < target,
            forall |i: int| hi as int <= i < count as int ==> #[trigger] arena.words@[shape_addr + 2 + i] > target,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let idx = shape_addr + 2 + mid;
        let mid_val = arena.read_word(idx);
        if mid_val == target {
            assert(mid < count);
            return Some(mid);
        } else if mid_val < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

/// Allocate a canonical `KIND_SHAPE` node in the Arena from strictly sorted `sym_ids`.
pub fn alloc_shape(arena: &mut Arena, sym_ids: &[u32]) -> (shape_addr: usize)
    requires
        old(arena).wf(),
        sym_ids@.len() <= 0x0000_FFFF_FFFF_FFFFnat,
        old(arena).words@.len() + 2 + sym_ids@.len() <= usize::MAX,
        spec_is_strictly_sorted_u32(sym_ids@),
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        final(arena).freeze_watermark <= shape_addr,
        shape_addr + 2 + sym_ids@.len() <= final(arena).words@.len(),
        spec_shape_matches_arena(final(arena), shape_addr, sym_ids@),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
{
    let n = sym_ids.len();
    let total_words = 2 + n;
    let shape_addr = arena.alloc_words(total_words);
    let hdr = pack_header(KIND_SHAPE, 0u8, n as u64);
    arena.write_word_mutable(shape_addr, hdr);

    // Deterministic FNV-1a 64-bit shape fingerprint for fast O(1) structural compatibility check
    let mut h: u64 = 0xcbf29ce484222325u64;
    let mut i: usize = 0;
    let arena_total = arena.len();
    while i < n
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= shape_addr,
            arena_total == arena.words@.len(),
            shape_addr + 2 + n <= arena_total,
            i <= n,
            n == sym_ids@.len(),
            arena.words@[shape_addr as int] == hdr,
            forall |k: int| 0 <= k < i ==> arena.words@[shape_addr + 2 + k] == sym_ids@[k] as u64,
            forall |k: int| 0 <= k < old(arena).freeze_watermark ==> arena.words@[k] == old(arena).words@[k],
        decreases n - i,
    {
        let sid = sym_ids[i] as u64;
        h = (h ^ sid).wrapping_mul(0x100000001b3u64);
        arena.write_word_mutable(shape_addr + 2 + i, sid);
        i = i + 1;
    }
    arena.write_word_mutable(shape_addr + 1, h);
    shape_addr
}

/// Allocate a `KIND_RECORD` node pointing to `shape_addr` with `field_vals`.
/// Notice `shape_addr` must be < `rec_addr` if strictly backward is desired, or within Ref44 range.
pub fn alloc_record(
    arena: &mut Arena,
    shape_addr: usize,
    field_vals: &[Val64],
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        shape_addr < old(arena).words@.len(),
        field_vals@.len() <= 0x0000_FFFF_FFFF_FFFFnat,
        old(arena).words@.len() + 2 + field_vals@.len() <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(rec_addr) => {
                final(arena).freeze_watermark <= rec_addr
                && rec_addr + 2 + field_vals@.len() <= final(arena).words@.len()
                && spec_header_kind(final(arena).words@[rec_addr as int]) == KIND_RECORD
                && spec_header_len(final(arena).words@[rec_addr as int]) == field_vals@.len() as u64
                && spec_val_tag(final(arena).words@[rec_addr + 1]) == ValTag::Ref44
                && spec_decode_ref44_kind(final(arena).words@[rec_addr + 1]) == KIND_SHAPE
                && spec_rel_target((rec_addr + 1) as nat, spec_decode_ref44_rel(final(arena).words@[rec_addr + 1]) as int) == (shape_addr as int)
                && (forall |k: int| 0 <= k < field_vals@.len() ==> final(arena).words@[rec_addr + 2 + k] == field_vals@[k].raw)
            },
            None => true,
        },
{
    let n = field_vals.len();
    let rec_addr = arena.alloc_words(2 + n);
    let arena_total0 = arena.len();
    assert(rec_addr + 2 + n <= arena_total0);
    let shape_ref = match make_rel_ref(KIND_SHAPE, rec_addr + 1, shape_addr) {
        Some(r) => r,
        None => {
            arena.free_words(rec_addr, 2 + n, false);
            return None;
        }
    };
    let hdr = pack_header(KIND_RECORD, 0u8, n as u64);
    arena.write_word_mutable(rec_addr, hdr);
    arena.write_word_mutable(rec_addr + 1, shape_ref.raw);
    let mut i: usize = 0;
    let arena_total = arena.len();
    while i < n
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= rec_addr,
            arena_total == arena.words@.len(),
            rec_addr + 2 + n <= arena_total,
            i <= n,
            n == field_vals@.len(),
            arena.words@[rec_addr as int] == hdr,
            arena.words@[rec_addr + 1] == shape_ref.raw,
            forall |k: int| 0 <= k < i ==> arena.words@[rec_addr + 2 + k] == field_vals@[k].raw,
            forall |k: int| 0 <= k < old(arena).freeze_watermark ==> arena.words@[k] == old(arena).words@[k],
        decreases n - i,
    {
        arena.write_word_mutable(rec_addr + 2 + i, field_vals[i].raw);
        i = i + 1;
    }
    Some(rec_addr)
}

/// Hybrid Record Field Update:
/// - If `rec_addr >= freeze_watermark`: O(1) in-place overwrite!
/// - If `rec_addr < freeze_watermark`: CoW clone of the record node (frozen words untouched)!
pub fn record_set_slot(
    arena: &mut Arena,
    rec_addr: usize,
    slot: usize,
    new_val: Val64,
) -> (res: Option<usize>)
    requires
        old(arena).wf(),
        rec_addr + 2 <= old(arena).words@.len(),
        spec_header_kind(old(arena).words@[rec_addr as int]) == KIND_RECORD,
        slot < spec_header_len(old(arena).words@[rec_addr as int]),
        rec_addr + 2 + spec_header_len(old(arena).words@[rec_addr as int]) <= old(arena).words@.len(),
        rec_addr < old(arena).freeze_watermark ==> rec_addr + 2 + spec_header_len(old(arena).words@[rec_addr as int]) <= old(arena).freeze_watermark,
        old(arena).words@.len() + 2 + spec_header_len(old(arena).words@[rec_addr as int]) <= usize::MAX,
    ensures
        final(arena).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
        match res {
            Some(out_addr) => {
                let count = spec_header_len(old(arena).words@[rec_addr as int]);
                final(arena).freeze_watermark <= out_addr
                && out_addr + 2 + count <= final(arena).words@.len()
                && spec_header_kind(final(arena).words@[out_addr as int]) == KIND_RECORD
                && spec_header_len(final(arena).words@[out_addr as int]) == count
                && final(arena).words@[out_addr + 2 + slot as int] == new_val.raw
                && (old(arena).freeze_watermark <= rec_addr ==> out_addr == rec_addr)
            },
            None => true,
        },
{
    let hdr = arena.read_word(rec_addr);
    let count = header_len(hdr) as usize;
    if arena.is_mutable_addr(rec_addr) {
        arena.write_word_mutable(rec_addr + 2 + slot, new_val.raw);
        return Some(rec_addr);
    }

    // Frozen path: CoW allocate new record and adjust shape_ref relative offset
    let old_shape_ref = Val64 { raw: arena.read_word(rec_addr + 1) };
    match val_tag(old_shape_ref) {
        ValTag::Ref44 => {},
        _ => return None,
    }
    let (_, old_rel) = decode_ref44(old_shape_ref);
    let shape_addr = match resolve_rel_addr(rec_addr + 1, old_rel, arena.len(), false) {
        Some(a) => a,
        None => return None,
    };

    let new_addr = arena.alloc_words(2 + count);
    let arena_total0 = arena.len();
    assert(new_addr + 2 + count <= arena_total0);
    let new_shape_ref = match make_rel_ref(KIND_SHAPE, new_addr + 1, shape_addr) {
        Some(r) => r,
        None => {
            arena.free_words(new_addr, 2 + count, false);
            return None;
        }
    };

    arena.write_word_mutable(new_addr, hdr);
    arena.write_word_mutable(new_addr + 1, new_shape_ref.raw);
    let mut i: usize = 0;
    let arena_total = arena.len();
    while i < count
        invariant
            arena.wf(),
            arena.freeze_watermark == old(arena).freeze_watermark,
            arena.freeze_watermark <= new_addr,
            arena_total == arena.words@.len(),
            new_addr + 2 + count <= arena_total,
            rec_addr + 2 + count <= old(arena).freeze_watermark,
            rec_addr < old(arena).freeze_watermark,
            i <= count,
            slot < count,
            count == spec_header_len(old(arena).words@[rec_addr as int]),
            arena.words@[new_addr as int] == hdr,
            arena.words@[new_addr + 1] == new_shape_ref.raw,
            spec_disjoint_from_all(FreeBlock { start: new_addr, len: (2 + count) as usize }, arena.free_lists@),
            forall |k: int| 0 <= k < old(arena).freeze_watermark ==> arena.words@[k] == old(arena).words@[k],
            forall |k: int| 0 <= k < i && k == slot as int
                ==> #[trigger] arena.words@[new_addr + 2 + k] == new_val.raw,
        decreases count - i,
    {
        let w = if i == slot {
            new_val.raw
        } else {
            let fv = Val64 { raw: arena.read_word(rec_addr + 2 + i) };
            match val_tag(fv) {
                ValTag::Ref44 => match rebase_val64(fv, rec_addr + 2 + i, new_addr + 2 + i, arena_total, false) {
                    Some(rv) => rv.raw,
                    None => {
                        arena.free_words(new_addr, 2 + count, false);
                        return None;
                    }
                },
                _ => fv.raw,
            }
        };
        arena.write_word_mutable(new_addr + 2 + i, w);
        i = i + 1;
    }
    Some(new_addr)
}

} // verus!
