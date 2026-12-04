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

pub open spec fn spec_fnv1a64_step(h: u64, b: u8) -> u64 {
    ((h ^ (b as u64)).wrapping_mul(0x100000001b3u64))
}

pub open spec fn spec_fnv1a64_prefix(s: Seq<u8>, len: int) -> u64
    decreases len,
{
    if len <= 0 {
        0xcbf29ce484222325u64
    } else {
        spec_fnv1a64_step(spec_fnv1a64_prefix(s, len - 1), s[len - 1])
    }
}

pub open spec fn spec_fnv1a64(s: Seq<u8>) -> u64 {
    spec_fnv1a64_prefix(s, s.len() as int)
}

pub fn fnv1a64(s: &[u8]) -> (h: u64)
    ensures
        h == spec_fnv1a64(s@),
{
    let mut h: u64 = 0xcbf29ce484222325u64;
    let mut i: usize = 0;
    let n = s.len();
    while i < n
        invariant
            i <= n,
            n == s@.len(),
            h == spec_fnv1a64_prefix(s@, i as int),
        decreases n - i,
    {
        h = (h ^ (s[i] as u64)).wrapping_mul(0x100000001b3u64);
        i = i + 1;
    }
    h
}

pub open spec fn spec_probe_pos(h: u64, mask: u64, cap: int, step: int) -> int {
    ((h & mask) as int + step) % cap
}

pub open spec fn spec_count_nonzero(b: Seq<u32>) -> int
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        (if b.last() != 0u32 { 1int } else { 0int }) + spec_count_nonzero(b.drop_last())
    }
}

proof fn lemma_and_mask_lt(h: u64, mask: u64, cap: u64)
    requires
        cap >= 2,
        mask + 1 == cap,
    ensures
        (h & mask) < cap,
{
    assert((h & mask) <= mask) by (bit_vector);
}

proof fn lemma_probe_step(home: int, cap: int, step: int)
    requires
        0 <= home < cap,
        0 <= step < cap,
    ensures
        home + step < cap ==> (home + step) == (home + step) % cap,
        home + step >= cap ==> (home + step - cap) == (home + step) % cap,
{
    assert(home + step < cap ==> (home + step) == (home + step) % cap) by (nonlinear_arith)
        requires 0 <= home < cap, 0 <= step < cap;
    assert(home + step >= cap ==> (home + step - cap) == (home + step) % cap) by (nonlinear_arith)
        requires 0 <= home < cap, 0 <= step < cap;
}

proof fn lemma_zero_vec_count(b: Seq<u32>)
    requires
        forall |i: int| 0 <= i < b.len() ==> b[i] == 0u32,
    ensures
        spec_count_nonzero(b) == 0,
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_zero_vec_count(b.drop_last());
    }
}

proof fn lemma_set_nonzero_count(old_b: Seq<u32>, pos: int, val: u32)
    requires
        0 <= pos < old_b.len(),
        old_b[pos] == 0u32,
        val != 0u32,
    ensures
        spec_count_nonzero(old_b.update(pos, val)) == spec_count_nonzero(old_b) + 1,
    decreases old_b.len(),
{
    let new_b = old_b.update(pos, val);
    if pos == old_b.len() - 1 {
        assert(new_b.drop_last() =~= old_b.drop_last());
    } else {
        assert(new_b.last() == old_b.last());
        assert(new_b.drop_last() =~= old_b.drop_last().update(pos, val));
        lemma_set_nonzero_count(old_b.drop_last(), pos, val);
    }
}

proof fn lemma_exists_zero_if_count_lt_len(b: Seq<u32>)
    requires
        spec_count_nonzero(b) < b.len(),
    ensures
        exists |p: int| 0 <= p < b.len() && b[p] == 0u32,
    decreases b.len(),
{
    if b.len() > 0 {
        if b.last() == 0u32 {
            assert(b[b.len() - 1] == 0u32);
        } else {
            lemma_exists_zero_if_count_lt_len(b.drop_last());
            let p = choose |p: int| 0 <= p < b.drop_last().len() && b.drop_last()[p] == 0u32;
            assert(b[p] == 0u32);
        }
    }
}

pub open spec fn spec_sym_in_buckets(buckets: Seq<u32>, h: u64, id: int) -> bool {
    let cap = buckets.len() as int;
    let mask = (buckets.len() - 1) as u64;
    exists |step: int|
        0 <= step < buckets.len()
        && buckets[#[trigger] spec_probe_pos(h, mask, cap, step)] == (id + 1) as u32
        && (forall |s: int| 0 <= s < step
            ==> buckets[#[trigger] spec_probe_pos(h, mask, cap, s)] != 0u32)
}

pub struct SymbolTable {
    pub symbols: Vec<Vec<u8>>,
    pub hashes: Vec<u64>,
    pub buckets: Vec<u32>,
}

impl SymbolTable {
    pub open spec fn wf(&self) -> bool {
        self.symbols@.len() <= 0x1FFF_FFFF_nat
        && self.hashes@.len() == self.symbols@.len()
        && (forall |i: int| 0 <= i < self.symbols@.len() ==> self.hashes@[i] == spec_fnv1a64(self.symbols@[i]@))
        && (forall |i: int, j: int|
            0 <= i < self.symbols@.len() && 0 <= j < self.symbols@.len() && i != j
            ==> self.symbols@[i]@ != self.symbols@[j]@)
        && (self.symbols@.len() == 0 ==> self.buckets@.len() == 0)
        && (self.symbols@.len() > 0 ==> (
            self.buckets@.len() >= 16
            && self.buckets@.len() >= 2 * self.symbols@.len()
            && self.buckets@.len() <= 0x4000_0000_nat
            && spec_count_nonzero(self.buckets@) == self.symbols@.len()
            && (forall |p: int| 0 <= p < self.buckets@.len() && self.buckets@[p] != 0u32
                ==> (self.buckets@[p] - 1) < self.symbols@.len())
            && (forall |id: int| 0 <= id < self.symbols@.len() ==>
                #[trigger] spec_sym_in_buckets(self.buckets@, self.hashes@[id], id))
        ))
    }

    pub fn new() -> (t: Self)
        ensures
            t.wf(),
            t.symbols@.len() == 0,
    {
        SymbolTable {
            symbols: Vec::new(),
            hashes: Vec::new(),
            buckets: Vec::new(),
        }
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
        if self.symbols.len() == 0 {
            return None;
        }
        let cap = self.buckets.len();
        let mask = (cap - 1) as u64;
        let h = fnv1a64(name);
        proof { lemma_and_mask_lt(h, mask, cap as u64); }
        let home = (h & mask) as usize;
        let mut step: usize = 0;
        while step < cap
            invariant
                self.wf(),
                self.symbols@.len() > 0,
                cap == self.buckets@.len(),
                (mask as int) + 1 == cap,
                cap >= 16,
                cap <= 0x4000_0000usize,
                h == spec_fnv1a64(name@),
                home == ((h & mask) as int),
                home < cap,
                step <= cap,
                forall |s: int| 0 <= s < step ==> (
                    self.buckets@[#[trigger] spec_probe_pos(h, mask, cap as int, s)] != 0u32
                    && self.symbols@[(self.buckets@[spec_probe_pos(h, mask, cap as int, s)] - 1) as int]@ != name@
                ),
            decreases cap - step,
        {
            let sum = home + step;
            let pos = if sum < cap { sum } else { sum - cap };
            proof { lemma_probe_step(home as int, cap as int, step as int); }
            assert(pos as int == spec_probe_pos(h, mask, cap as int, step as int));
            let entry = self.buckets[pos];
            if entry == 0u32 {
                assert forall |id: int| 0 <= id < self.symbols@.len()
                    implies self.symbols@[id]@ != name@
                by {
                    if self.symbols@[id]@ == name@ {
                        assert(self.hashes@[id] == h);
                        assert(spec_sym_in_buckets(self.buckets@, h, id));
                        let step_id = choose |step_id: int|
                            0 <= step_id < cap
                            && self.buckets@[#[trigger] spec_probe_pos(h, mask, cap as int, step_id)] == (id + 1) as u32
                            && (forall |s: int| 0 <= s < step_id
                                ==> self.buckets@[#[trigger] spec_probe_pos(h, mask, cap as int, s)] != 0u32);
                        if step_id < step as int {
                            let idx = spec_probe_pos(h, mask, cap as int, step_id);
                            assert(self.buckets@[idx] == (id + 1) as u32);
                            assert(self.symbols@[id]@ != name@);
                        } else if step_id == step as int {
                            assert(self.buckets@[pos as int] == (id + 1) as u32);
                        } else {
                            let idx = spec_probe_pos(h, mask, cap as int, step as int);
                            assert(self.buckets@[idx] != 0u32);
                        }
                    }
                };
                return None;
            }
            let cand = (entry - 1) as usize;
            if self.hashes[cand] == h && bytes_eq(self.symbols[cand].as_slice(), name) {
                return Some(cand as u32);
            }
            step = step + 1;
        }
        proof {
            lemma_exists_zero_if_count_lt_len(self.buckets@);
            let pz = choose |pz: int| 0 <= pz < cap && self.buckets@[pz] == 0u32;
            let s_zero = if pz >= home as int { pz - home as int } else { (cap as int) + pz - home as int };
            assert(0 <= s_zero < cap);
            lemma_probe_step(home as int, cap as int, s_zero);
            assert(spec_probe_pos(h, mask, cap as int, s_zero) == pz);
            assert(self.buckets@[pz] != 0u32);
        }
        None
    }

    fn insert_bucket(buckets: &mut Vec<u32>, hashes: &Vec<u64>, id: usize)
        requires
            id < hashes@.len(),
            old(buckets)@.len() >= 16,
            old(buckets)@.len() >= 2 * (id + 1),
            old(buckets)@.len() <= 0x4000_0000_nat,
            spec_count_nonzero(old(buckets)@) == id as int,
            forall |p: int| 0 <= p < old(buckets)@.len() && old(buckets)@[p] != 0u32
                ==> (old(buckets)@[p] - 1) < id as int,
            forall |j: int| 0 <= j < id as int ==>
                #[trigger] spec_sym_in_buckets(old(buckets)@, hashes@[j], j),
        ensures
            final(buckets)@.len() == old(buckets)@.len(),
            spec_count_nonzero(final(buckets)@) == (id + 1) as int,
            forall |p: int| 0 <= p < final(buckets)@.len() && final(buckets)@[p] != 0u32
                ==> (final(buckets)@[p] - 1) < (id + 1) as int,
            forall |j: int| 0 <= j < (id + 1) as int ==>
                #[trigger] spec_sym_in_buckets(final(buckets)@, hashes@[j], j),
    {
        let cap = buckets.len();
        let mask = (cap - 1) as u64;
        let h = hashes[id];
        proof { lemma_and_mask_lt(h, mask, cap as u64); }
        let home = (h & mask) as usize;
        let ghost pre_b = buckets@;
        let mut step: usize = 0;
        while step < cap
            invariant
                id < hashes@.len(),
                cap == old(buckets)@.len(),
                cap == buckets@.len(),
                cap >= 16,
                cap >= 2 * (id + 1),
                cap <= 0x4000_0000usize,
                (mask as int) + 1 == cap,
                h == hashes@[id as int],
                buckets@ == pre_b,
                spec_count_nonzero(buckets@) == id as int,
                home == ((h & mask) as int),
                home < cap,
                step <= cap,
                forall |p: int| 0 <= p < cap && buckets@[p] != 0u32
                    ==> (buckets@[p] - 1) < id as int,
                forall |s: int| 0 <= s < step
                    ==> buckets@[#[trigger] spec_probe_pos(h, mask, cap as int, s)] != 0u32,
                forall |j: int| 0 <= j < id as int ==>
                    #[trigger] spec_sym_in_buckets(buckets@, hashes@[j], j),
            decreases cap - step,
        {
            let sum = home + step;
            let pos = if sum < cap { sum } else { sum - cap };
            proof { lemma_probe_step(home as int, cap as int, step as int); }
            assert(pos as int == spec_probe_pos(h, mask, cap as int, step as int));
            if buckets[pos] == 0u32 {
                proof { lemma_set_nonzero_count(pre_b, pos as int, (id + 1) as u32); }
                buckets.set(pos, (id + 1) as u32);
                assert forall |j: int| 0 <= j < (id + 1) as int implies
                    #[trigger] spec_sym_in_buckets(buckets@, hashes@[j], j)
                by {
                    if j == id as int {
                        assert(hashes@[j] == h);
                        assert(buckets@[spec_probe_pos(h, mask, cap as int, step as int)] == (j + 1) as u32);
                    } else {
                        assert(spec_sym_in_buckets(pre_b, hashes@[j], j));
                        let st = choose |st: int|
                            0 <= st < cap
                            && pre_b[#[trigger] spec_probe_pos(hashes@[j], mask, cap as int, st)] == (j + 1) as u32
                            && (forall |s: int| 0 <= s < st
                                ==> pre_b[#[trigger] spec_probe_pos(hashes@[j], mask, cap as int, s)] != 0u32);
                        assert(spec_probe_pos(hashes@[j], mask, cap as int, st) != pos as int);
                        assert(buckets@[spec_probe_pos(hashes@[j], mask, cap as int, st)] == (j + 1) as u32);
                        assert forall |s: int| 0 <= s < st implies
                            buckets@[#[trigger] spec_probe_pos(hashes@[j], mask, cap as int, s)] != 0u32
                        by {
                            assert(pre_b[spec_probe_pos(hashes@[j], mask, cap as int, s)] != 0u32);
                        };
                    }
                };
                return;
            }
            step = step + 1;
        }
        proof {
            lemma_exists_zero_if_count_lt_len(buckets@);
            let pz = choose |pz: int| 0 <= pz < cap && buckets@[pz] == 0u32;
            let s_zero = if pz >= home as int { pz - home as int } else { (cap as int) + pz - home as int };
            assert(0 <= s_zero < cap);
            lemma_probe_step(home as int, cap as int, s_zero);
            assert(spec_probe_pos(h, mask, cap as int, s_zero) == pz);
            assert(buckets@[pz] != 0u32);
        }
    }

    fn ensure_capacity(&mut self, next_count: usize)
        requires
            old(self).wf(),
            next_count >= 1,
            next_count <= 0x1FFF_FFFF_usize,
            next_count >= old(self).symbols@.len(),
        ensures
            final(self).symbols@ == old(self).symbols@,
            final(self).hashes@ == old(self).hashes@,
            final(self).buckets@.len() >= 16,
            final(self).buckets@.len() >= 2 * (next_count as int),
            final(self).buckets@.len() <= 0x4000_0000_nat,
            spec_count_nonzero(final(self).buckets@) == final(self).symbols@.len(),
            forall |p: int| 0 <= p < final(self).buckets@.len() && final(self).buckets@[p] != 0u32
                ==> (final(self).buckets@[p] - 1) < final(self).symbols@.len(),
            forall |id: int| 0 <= id < final(self).symbols@.len() ==>
                #[trigger] spec_sym_in_buckets(final(self).buckets@, final(self).hashes@[id], id),
    {
        if self.buckets.len() >= 16 && self.buckets.len() / 2 >= next_count {
            return;
        }
        let mut new_cap: usize = 16;
        while new_cap / 2 < next_count && new_cap <= 0x2000_0000usize
            invariant
                new_cap >= 16,
                new_cap <= 0x4000_0000usize,
            decreases 0x4000_0000usize - new_cap,
        {
            new_cap = new_cap * 2;
        }
        if new_cap / 2 < next_count {
            new_cap = 0x4000_0000usize;
        }
        let mut new_buckets: Vec<u32> = Vec::with_capacity(new_cap);
        let mut k: usize = 0;
        while k < new_cap
            invariant
                k <= new_cap,
                new_buckets@.len() == k,
                forall |i: int| 0 <= i < k ==> new_buckets@[i] == 0u32,
            decreases new_cap - k,
        {
            new_buckets.push(0u32);
            k = k + 1;
        }
        proof { lemma_zero_vec_count(new_buckets@); }
        let n = self.symbols.len();
        let mut id: usize = 0;
        while id < n
            invariant
                self.wf(),
                n == self.symbols@.len(),
                id <= n,
                new_cap >= 16,
                new_cap >= 2 * (next_count as int),
                next_count >= n,
                new_cap <= 0x4000_0000usize,
                new_buckets@.len() == new_cap,
                spec_count_nonzero(new_buckets@) == id as int,
                forall |p: int| 0 <= p < new_cap && new_buckets@[p] != 0u32
                    ==> (new_buckets@[p] - 1) < id as int,
                forall |j: int| 0 <= j < id ==>
                    #[trigger] spec_sym_in_buckets(new_buckets@, self.hashes@[j], j),
            decreases n - id,
        {
            Self::insert_bucket(&mut new_buckets, &self.hashes, id);
            id = id + 1;
        }
        self.buckets = new_buckets;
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
                if self.symbols.len() >= 0x1FFF_FFFFusize {
                    return None;
                }
                let id = self.symbols.len();
                let next_count = id + 1;
                self.ensure_capacity(next_count);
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
                let h = fnv1a64(name);
                self.symbols.push(copy);
                self.hashes.push(h);
                Self::insert_bucket(&mut self.buckets, &self.hashes, id);
                Some(id as u32)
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

// ---- ShapeCache (deduplicates KIND_SHAPE allocations across records) ----

pub struct ShapeCacheEntry {
    pub hash: u64,
    pub shape_addr: usize,
    pub field_count: usize,
}

pub struct ShapeCache {
    pub entries: Vec<ShapeCacheEntry>,
    pub buckets: Vec<u32>,
}

impl ShapeCache {
    pub open spec fn wf(&self) -> bool {
        self.entries@.len() <= 0x1FFF_FFFF_nat
        && (self.entries@.len() == 0 ==> self.buckets@.len() == 0)
        && (self.entries@.len() > 0 ==> (
            self.buckets@.len() >= 16
            && self.buckets@.len() >= 2 * self.entries@.len()
            && self.buckets@.len() <= 0x4000_0000_nat
            && (forall |p: int| 0 <= p < self.buckets@.len() && self.buckets@[p] != 0u32
                ==> (self.buckets@[p] - 1) < self.entries@.len())
        ))
    }

    pub fn new() -> (c: Self)
        ensures c.wf(),
    {
        ShapeCache {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn ensure_capacity(&mut self, next_count: usize)
        requires
            old(self).wf(),
            next_count >= 1,
            next_count <= 0x1FFF_FFFF_usize,
            next_count >= old(self).entries@.len(),
        ensures
            final(self).entries@ == old(self).entries@,
            final(self).buckets@.len() >= 16,
            final(self).buckets@.len() >= 2 * (next_count as int),
            final(self).buckets@.len() <= 0x4000_0000_nat,
            forall |p: int| 0 <= p < final(self).buckets@.len() && final(self).buckets@[p] != 0u32
                ==> (final(self).buckets@[p] - 1) < final(self).entries@.len(),
    {
        if self.buckets.len() >= 16 && self.buckets.len() / 2 >= next_count {
            return;
        }
        let mut new_cap: usize = 16;
        while new_cap / 2 < next_count && new_cap <= 0x2000_0000usize
            invariant
                new_cap >= 16,
                new_cap <= 0x4000_0000usize,
            decreases 0x4000_0000usize - new_cap,
        {
            new_cap = new_cap * 2;
        }
        if new_cap / 2 < next_count {
            new_cap = 0x4000_0000usize;
        }
        let mut new_buckets: Vec<u32> = Vec::with_capacity(new_cap);
        let mut k: usize = 0;
        while k < new_cap
            invariant
                k <= new_cap,
                new_buckets@.len() == k,
                forall |i: int| 0 <= i < k ==> new_buckets@[i] == 0u32,
            decreases new_cap - k,
        {
            new_buckets.push(0u32);
            k = k + 1;
        }
        let mask = (new_cap - 1) as u64;
        let n = self.entries.len();
        let mut id: usize = 0;
        while id < n
            invariant
                self.wf(),
                n == self.entries@.len(),
                id <= n,
                new_cap >= 16,
                new_cap >= 2 * (next_count as int),
                next_count >= n,
                new_cap <= 0x4000_0000usize,
                (mask as int) + 1 == new_cap,
                new_buckets@.len() == new_cap,
                forall |p: int| 0 <= p < new_cap && new_buckets@[p] != 0u32
                    ==> (new_buckets@[p] - 1) < n as int,
            decreases n - id,
        {
            let h = self.entries[id].hash;
            proof { lemma_and_mask_lt(h, mask, new_cap as u64); }
            let home = (h & mask) as usize;
            let mut step: usize = 0;
            while step < new_cap
                invariant
                    id < n,
                    new_cap >= 16,
                    new_cap <= 0x4000_0000usize,
                    (mask as int) + 1 == new_cap,
                    new_buckets@.len() == new_cap,
                    home == ((h & mask) as int),
                    home < new_cap,
                    step <= new_cap,
                    forall |p: int| 0 <= p < new_cap && new_buckets@[p] != 0u32
                        ==> (new_buckets@[p] - 1) < n as int,
                decreases new_cap - step,
            {
                let sum = home + step;
                let pos = if sum < new_cap { sum } else { sum - new_cap };
                if new_buckets[pos] == 0u32 {
                    new_buckets.set(pos, (id + 1) as u32);
                    break;
                }
                step = step + 1;
            }
            id = id + 1;
        }
        self.buckets = new_buckets;
    }
}

pub fn shape_hash_u32(sym_ids: &[u32]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325u64;
    let mut i: usize = 0;
    let n = sym_ids.len();
    while i < n
        invariant i <= n, n == sym_ids@.len(),
        decreases n - i,
    {
        h = (h ^ (sym_ids[i] as u64)).wrapping_mul(0x100000001b3u64);
        i = i + 1;
    }
    h
}

pub fn shape_matches_slice(arena: &Arena, shape_addr: usize, sym_ids: &[u32]) -> (matched: bool)
    requires
        arena.wf(),
    ensures
        matched ==> spec_shape_matches_arena(arena, shape_addr, sym_ids@),
{
    let n = sym_ids.len();
    let alen = arena.len();
    if shape_addr >= alen || alen - shape_addr < 2 || n > alen - shape_addr - 2 {
        return false;
    }
    let hdr = arena.read_word(shape_addr);
    if header_kind(hdr) != KIND_SHAPE || header_len(hdr) != n as u64 {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            arena.wf(),
            alen == arena.words@.len(),
            shape_addr + 2 + n <= alen,
            i <= n,
            n == sym_ids@.len(),
            forall |k: int| 0 <= k < i ==> arena.words@[shape_addr + 2 + k] == sym_ids@[k] as u64,
        decreases n - i,
    {
        if arena.read_word(shape_addr + 2 + i) != sym_ids[i] as u64 {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn get_or_alloc_shape(
    arena: &mut Arena,
    cache: &mut ShapeCache,
    sym_ids: &[u32],
) -> (shape_addr: usize)
    requires
        old(arena).wf(),
        old(cache).wf(),
        sym_ids@.len() <= 0x0000_FFFF_FFFF_FFFFnat,
        old(arena).words@.len() + 2 + sym_ids@.len() <= usize::MAX,
        spec_is_strictly_sorted_u32(sym_ids@),
    ensures
        final(arena).wf(),
        final(cache).wf(),
        final(arena).freeze_watermark == old(arena).freeze_watermark,
        final(arena).words@.len() >= old(arena).words@.len(),
        shape_addr + 2 + sym_ids@.len() <= final(arena).words@.len(),
        spec_shape_matches_arena(final(arena), shape_addr, sym_ids@),
        forall |i: int| 0 <= i < old(arena).freeze_watermark ==> final(arena).words@[i] == old(arena).words@[i],
{
    let n = sym_ids.len();
    let h = shape_hash_u32(sym_ids);
    if cache.entries.len() > 0 {
        let cap = cache.buckets.len();
        let mask = (cap - 1) as u64;
        proof { lemma_and_mask_lt(h, mask, cap as u64); }
        let home = (h & mask) as usize;
        let mut step: usize = 0;
        while step < cap
            invariant
                arena.wf(),
                cache.wf(),
                cache.entries@.len() > 0,
                cap == cache.buckets@.len(),
                cap >= 16,
                cap <= 0x4000_0000usize,
                (mask as int) + 1 == cap,
                home == ((h & mask) as int),
                home < cap,
                step <= cap,
            decreases cap - step,
        {
            let sum = home + step;
            let pos = if sum < cap { sum } else { sum - cap };
            let entry_idx = cache.buckets[pos];
            if entry_idx == 0u32 {
                break;
            }
            let idx = (entry_idx - 1) as usize;
            let e = &cache.entries[idx];
            if e.hash == h && e.field_count == n {
                if shape_matches_slice(arena, e.shape_addr, sym_ids) {
                    return e.shape_addr;
                }
            }
            step = step + 1;
        }
    }
    let shape_addr = alloc_shape(arena, sym_ids);
    if cache.entries.len() < 0x1FFF_FFFFusize {
        let id = cache.entries.len();
        cache.ensure_capacity(id + 1);
        cache.entries.push(ShapeCacheEntry {
            hash: h,
            shape_addr,
            field_count: n,
        });
        let cap = cache.buckets.len();
        let mask = (cap - 1) as u64;
        proof { lemma_and_mask_lt(h, mask, cap as u64); }
        let home = (h & mask) as usize;
        let mut step: usize = 0;
        while step < cap
            invariant
                cache.entries@.len() == id + 1,
                cap == cache.buckets@.len(),
                cap >= 16,
                cap >= 2 * (id + 1),
                cap <= 0x4000_0000usize,
                (mask as int) + 1 == cap,
                home == ((h & mask) as int),
                home < cap,
                step <= cap,
                forall |p: int| 0 <= p < cap && cache.buckets@[p] != 0u32
                    ==> (cache.buckets@[p] - 1) < cache.entries@.len(),
            decreases cap - step,
        {
            let sum = home + step;
            let pos = if sum < cap { sum } else { sum - cap };
            if cache.buckets[pos] == 0u32 {
                cache.buckets.set(pos, (id + 1) as u32);
                break;
            }
            step = step + 1;
        }
    }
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
