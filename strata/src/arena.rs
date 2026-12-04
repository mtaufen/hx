use vstd::prelude::*;

verus! {

// ============================================================================
// Hybrid Arena: Watermark-Gated Transients + Segregated Free-Lists + Scrubbing
// ============================================================================
//
// Words at index < freeze_watermark are IMMUTABLE (safe for lock-free reads,
// CoW structural sharing, and zero-copy wire snapshots).
// Words at index >= freeze_watermark are MUTABLE and managed by segregated
// size-classed free-lists, enabling O(1) in-place mutation, deletion, and
// immediate secure-zeroing back to free-lists without leaking dead slack.

pub const NUM_FREE_CLASSES: usize = 8;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct FreeBlock {
    pub start: usize,
    pub len: usize,
}

pub open spec fn spec_disjoint(a: FreeBlock, b: FreeBlock) -> bool {
    a.start + a.len <= b.start || b.start + b.len <= a.start
}

pub open spec fn spec_in_mutable(blk: FreeBlock, watermark: usize, total_len: nat) -> bool {
    watermark <= blk.start && blk.len >= 1 && (blk.start + blk.len) <= total_len
}

pub open spec fn spec_disjoint_from_bucket(blk: FreeBlock, bucket: Seq<FreeBlock>) -> bool {
    forall |i: int| 0 <= i < bucket.len() ==> spec_disjoint(blk, bucket[i])
}

pub open spec fn spec_disjoint_from_all(blk: FreeBlock, buckets: Seq<Vec<FreeBlock>>) -> bool {
    forall |b: int| 0 <= b < buckets.len() ==> spec_disjoint_from_bucket(blk, buckets[b]@)
}

pub fn size_class(words: usize) -> (c: usize)
    requires
        words >= 1,
    ensures
        c < NUM_FREE_CLASSES,
{
    if words <= 1 { 0 }
    else if words <= 2 { 1 }
    else if words <= 4 { 2 }
    else if words <= 8 { 3 }
    else if words <= 16 { 4 }
    else if words <= 32 { 5 }
    else if words <= 64 { 6 }
    else { 7 }
}

pub open spec fn spec_block_marked_free(blk: FreeBlock, free_map: Seq<bool>) -> bool {
    forall |w: int| blk.start <= w < blk.start + blk.len ==> free_map[w]
}

pub struct Arena {
    pub words: Vec<u64>,
    pub freeze_watermark: usize,
    pub free_lists: Vec<Vec<FreeBlock>>,
    pub free_map: Vec<bool>,
}

impl Arena {
    pub open spec fn wf(&self) -> bool {
        self.freeze_watermark <= self.words@.len()
        && self.free_map@.len() == self.words@.len()
        && self.free_lists@.len() == NUM_FREE_CLASSES
        && (forall |b: int, i: int|
            0 <= b < self.free_lists@.len() && 0 <= i < self.free_lists@[b]@.len()
            ==> spec_in_mutable(self.free_lists@[b]@[i], self.freeze_watermark, self.words@.len())
                && spec_block_marked_free(self.free_lists@[b]@[i], self.free_map@))
        && (forall |b1: int, i1: int, b2: int, i2: int|
            0 <= b1 < self.free_lists@.len() && 0 <= i1 < self.free_lists@[b1]@.len()
            && 0 <= b2 < self.free_lists@.len() && 0 <= i2 < self.free_lists@[b2]@.len()
            && (b1 != b2 || i1 != i2)
            ==> spec_disjoint(self.free_lists@[b1]@[i1], self.free_lists@[b2]@[i2]))
    }

    pub fn new() -> (a: Self)
        ensures
            a.wf(),
            a.words@.len() == 0,
            a.freeze_watermark == 0,
    {
        let mut free_lists: Vec<Vec<FreeBlock>> = Vec::with_capacity(NUM_FREE_CLASSES);
        let mut k: usize = 0;
        while k < NUM_FREE_CLASSES
            invariant
                k <= NUM_FREE_CLASSES,
                free_lists@.len() == k,
                forall |b: int| 0 <= b < free_lists@.len() ==> free_lists@[b]@.len() == 0,
            decreases NUM_FREE_CLASSES - k,
        {
            free_lists.push(Vec::new());
            k = k + 1;
        }
        Arena {
            words: Vec::new(),
            freeze_watermark: 0,
            free_lists,
            free_map: Vec::new(),
        }
    }

    pub fn len(&self) -> (n: usize)
        requires self.wf(),
        ensures n == self.words@.len(),
    {
        self.words.len()
    }

    pub fn is_mutable_addr(&self, word_idx: usize) -> (m: bool)
        requires self.wf(),
        ensures m == (self.freeze_watermark <= word_idx && word_idx < self.words@.len()),
    {
        word_idx >= self.freeze_watermark && word_idx < self.words.len()
    }

    pub fn read_word(&self, word_idx: usize) -> (w: u64)
        requires
            self.wf(),
            word_idx < self.words@.len(),
        ensures
            w == self.words@[word_idx as int],
    {
        self.words[word_idx]
    }

    /// In-place mutable write: statically impossible below `freeze_watermark`.
    pub fn write_word_mutable(&mut self, word_idx: usize, val: u64)
        requires
            old(self).wf(),
            old(self).freeze_watermark <= word_idx,
            word_idx < old(self).words@.len(),
        ensures
            final(self).wf(),
            final(self).freeze_watermark == old(self).freeze_watermark,
            final(self).free_lists@ == old(self).free_lists@,
            final(self).words@ == old(self).words@.update(word_idx as int, val),
    {
        self.words.set(word_idx, val);
    }

    /// O(1) Freeze / Snapshot: advances `freeze_watermark` to `words.len()`.
    /// Existing words are completely untouched; future edits on `< freeze_watermark` must CoW.
    pub fn freeze(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).words@ == old(self).words@,
            final(self).freeze_watermark == final(self).words@.len(),
            forall |b: int| 0 <= b < final(self).free_lists@.len() ==> final(self).free_lists@[b]@.len() == 0,
    {
        self.freeze_watermark = self.words.len();
        let mut b: usize = 0;
        while b < NUM_FREE_CLASSES
            invariant
                b <= NUM_FREE_CLASSES,
                self.free_lists@.len() == NUM_FREE_CLASSES,
                forall |j: int| 0 <= j < b ==> self.free_lists@[j]@.len() == 0,
            decreases NUM_FREE_CLASSES - b,
        {
            let mut empty_vec: Vec<FreeBlock> = Vec::new();
            self.free_lists.set(b, empty_vec);
            b = b + 1;
        }
    }

    /// Allocate `n` contiguous 64-bit words in the mutable region (>= freeze_watermark).
    /// Reuses segregated free-list blocks (splitting excess) before growing `words`.
    pub fn alloc_words(&mut self, n: usize) -> (start: usize)
        requires
            old(self).wf(),
            n >= 1,
            old(self).words@.len() + n <= usize::MAX,
        ensures
            final(self).wf(),
            final(self).freeze_watermark == old(self).freeze_watermark,
            final(self).freeze_watermark <= start,
            start + n <= final(self).words@.len(),
            final(self).words@.len() >= old(self).words@.len(),
            forall |i: int| 0 <= i < old(self).freeze_watermark ==> final(self).words@[i] == old(self).words@[i],
            spec_disjoint_from_all(FreeBlock { start, len: n }, final(self).free_lists@),
    {
        let start_class = size_class(n);
        let mut c = start_class;
        while c < NUM_FREE_CLASSES
            invariant
                self.wf(),
                self.freeze_watermark == old(self).freeze_watermark,
                self.words@ == old(self).words@,
                self.free_map@ == old(self).free_map@,
                start_class <= c <= NUM_FREE_CLASSES,
                n >= 1,
            decreases NUM_FREE_CLASSES - c,
        {
            let bucket_len = self.free_lists[c].len();
            let mut idx: usize = bucket_len;
            let mut steps: usize = 0usize;
            while idx > 0 && steps < 16usize
                invariant
                    self.wf(),
                    self.freeze_watermark == old(self).freeze_watermark,
                    self.words@ == old(self).words@,
                    self.free_map@ == old(self).free_map@,
                    c < NUM_FREE_CLASSES,
                    bucket_len == self.free_lists@[c as int]@.len(),
                    idx <= bucket_len,
                    steps <= 16usize,
                    n >= 1,
                decreases idx,
            {
                idx = idx - 1;
                steps = steps + 1;
                let blk = self.free_lists[c][idx];
                if blk.len >= n {
                    let words_len = self.words.len();
                    assert(spec_in_mutable(blk, self.freeze_watermark, words_len as nat));
                    assert(blk.start + blk.len <= words_len);
                    assert(blk.start + n <= words_len);
                    // Swap-remove blk from bucket c using Vec::swap on self.free_lists
                    let mut lists: Vec<Vec<FreeBlock>> = Vec::new();
                    std::mem::swap(&mut lists, &mut self.free_lists);
                    let mut bucket: Vec<FreeBlock> = Vec::new();
                    let last_b = lists[c].len() - 1;
                    // Move bucket out via Vec::set + swap? Wait: lists[c] can be swapped with bucket!
                    std::mem::swap(&mut bucket, &mut lists[c]);
                    let last = bucket.len() - 1;
                    if idx != last {
                        let tail_blk = bucket[last];
                        bucket.set(idx, tail_blk);
                    }
                    let _ = bucket.pop();
                    std::mem::swap(&mut lists[c], &mut bucket);

                    let start = blk.start;
                    let rem = blk.len - n;
                    let alloc_blk = FreeBlock { start, len: n };
                    assert(spec_disjoint_from_all(alloc_blk, lists@)) by {
                        assert forall |b: int, i: int|
                            0 <= b < lists@.len() && 0 <= i < lists@[b]@.len()
                            implies spec_disjoint(alloc_blk, lists@[b]@[i])
                        by {
                            assert(spec_disjoint(blk, lists@[b]@[i]));
                        };
                    };
                    if rem > 0 {
                        let rem_blk = FreeBlock { start: start + n, len: rem };
                        assert(spec_disjoint(alloc_blk, rem_blk));
                        assert(spec_disjoint_from_all(rem_blk, lists@)) by {
                            assert forall |b: int, i: int|
                                0 <= b < lists@.len() && 0 <= i < lists@[b]@.len()
                                implies spec_disjoint(rem_blk, lists@[b]@[i])
                            by {
                                assert(spec_disjoint(blk, lists@[b]@[i]));
                            };
                        };
                        let rem_class = size_class(rem);
                        let mut rem_bucket: Vec<FreeBlock> = Vec::new();
                        std::mem::swap(&mut rem_bucket, &mut lists[rem_class]);
                        rem_bucket.push(rem_blk);
                        std::mem::swap(&mut lists[rem_class], &mut rem_bucket);
                    }
                    std::mem::swap(&mut self.free_lists, &mut lists);

                    // Zero-initialize allocated words and clear free_map bits
                    let mut z: usize = 0;
                    while z < n
                        invariant
                            self.freeze_watermark == old(self).freeze_watermark,
                            self.words@.len() == old(self).words@.len(),
                            self.free_map@.len() == self.words@.len(),
                            self.freeze_watermark <= start,
                            start + n <= self.words@.len(),
                            self.words@.len() <= usize::MAX,
                            z <= n,
                            self.free_lists@.len() == NUM_FREE_CLASSES,
                            forall |b: int, i: int|
                                0 <= b < self.free_lists@.len() && 0 <= i < self.free_lists@[b]@.len()
                                ==> spec_in_mutable(self.free_lists@[b]@[i], self.freeze_watermark, self.words@.len())
                                    && spec_block_marked_free(self.free_lists@[b]@[i], self.free_map@),
                            forall |b1: int, i1: int, b2: int, i2: int|
                                0 <= b1 < self.free_lists@.len() && 0 <= i1 < self.free_lists@[b1]@.len()
                                && 0 <= b2 < self.free_lists@.len() && 0 <= i2 < self.free_lists@[b2]@.len()
                                && (b1 != b2 || i1 != i2)
                                ==> spec_disjoint(self.free_lists@[b1]@[i1], self.free_lists@[b2]@[i2]),
                            forall |i: int| 0 <= i < old(self).freeze_watermark ==> self.words@[i] == old(self).words@[i],
                            spec_disjoint_from_all(FreeBlock { start, len: n }, self.free_lists@),
                        decreases n - z,
                    {
                        self.words.set(start + z, 0u64);
                        self.free_map.set(start + z, false);
                        z = z + 1;
                    }
                    return start;
                }
            }
            c = c + 1;
        }

        // No suitable free block; append at tail
        let start = self.words.len();
        let mut z: usize = 0;
        while z < n
            invariant
                self.wf(),
                self.freeze_watermark == old(self).freeze_watermark,
                start == old(self).words@.len(),
                self.words@.len() == start + z,
                self.free_map@.len() == self.words@.len(),
                z <= n,
                start + n <= usize::MAX,
                forall |i: int| 0 <= i < old(self).freeze_watermark ==> self.words@[i] == old(self).words@[i],
                forall |b: int, i: int|
                    0 <= b < self.free_lists@.len() && 0 <= i < self.free_lists@[b]@.len()
                    ==> self.free_lists@[b]@[i].start + self.free_lists@[b]@[i].len <= start,
            decreases n - z,
        {
            self.words.push(0u64);
            self.free_map.push(false);
            z = z + 1;
        }
        start
    }

    /// Return a mutable block to the segregated free-lists.
    /// When `secure` is true, every word in `[start, start + len)` is scrubbed to 0 first.
    pub fn free_words(&mut self, start: usize, len: usize, secure: bool)
        requires
            old(self).wf(),
            old(self).freeze_watermark <= start,
            len >= 1,
            start + len <= old(self).words@.len(),
            spec_disjoint_from_all(FreeBlock { start, len }, old(self).free_lists@),
        ensures
            final(self).wf(),
            final(self).freeze_watermark == old(self).freeze_watermark,
            final(self).words@.len() == old(self).words@.len(),
            forall |i: int| 0 <= i < start ==> final(self).words@[i] == old(self).words@[i],
            forall |i: int| start + len <= i < final(self).words@.len() ==> final(self).words@[i] == old(self).words@[i],
            secure ==> forall |i: int| start <= i < start + len ==> final(self).words@[i] == 0u64,
    {
        if secure {
            let total_len = self.words.len();
            let mut z: usize = 0;
            while z < len
                invariant
                    self.wf(),
                    self.freeze_watermark == old(self).freeze_watermark,
                    self.words@.len() == old(self).words@.len(),
                    total_len == self.words@.len(),
                    self.freeze_watermark <= start,
                    start + len <= total_len,
                    z <= len,
                    self.free_lists@ == old(self).free_lists@,
                    spec_disjoint_from_all(FreeBlock { start, len }, self.free_lists@),
                    forall |i: int| 0 <= i < start ==> self.words@[i] == old(self).words@[i],
                    forall |i: int| start + len <= i < self.words@.len() ==> self.words@[i] == old(self).words@[i],
                    forall |i: int| start <= i < start + z ==> self.words@[i] == 0u64,
                decreases len - z,
            {
                self.words.set(start + z, 0u64);
                z = z + 1;
            }
        }
        let total_words = self.words.len();
        let mut m: usize = 0;
        while m < len
            invariant
                self.wf(),
                self.freeze_watermark == old(self).freeze_watermark,
                self.words@.len() == old(self).words@.len(),
                total_words == self.words@.len(),
                self.freeze_watermark <= start,
                start + len <= total_words,
                m <= len,
                self.free_lists@ == old(self).free_lists@,
                spec_disjoint_from_all(FreeBlock { start, len }, self.free_lists@),
                forall |i: int| 0 <= i < start ==> self.words@[i] == old(self).words@[i],
                forall |i: int| start + len <= i < self.words@.len() ==> self.words@[i] == old(self).words@[i],
                secure ==> forall |i: int| start <= i < start + len ==> self.words@[i] == 0u64,
                forall |k: int| start <= k < start + m ==> self.free_map@[k],
            decreases len - m,
        {
            self.free_map.set(start + m, true);
            m = m + 1;
        }
        let c = size_class(len);
        let mut bucket = Vec::new();
        std::mem::swap(&mut bucket, &mut self.free_lists[c]);
        bucket.push(FreeBlock { start, len });
        std::mem::swap(&mut self.free_lists[c], &mut bucket);
    }

    /// Checked reclamation of a mutable block back to the segregated free-lists.
    /// Verifies in O(len) via `free_map` that `[start, start + len)` is within the mutable region
    /// and does not overlap any existing free block (preventing double-free corruption).
    pub fn try_free_words(&mut self, start: usize, len: usize, secure: bool) -> (freed: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).freeze_watermark == old(self).freeze_watermark,
            final(self).words@.len() == old(self).words@.len(),
            freed ==> (
                old(self).freeze_watermark <= start
                && len >= 1
                && start + len <= old(self).words@.len()
                && (forall |i: int| 0 <= i < start ==> final(self).words@[i] == old(self).words@[i])
                && (forall |i: int| start + len <= i < final(self).words@.len() ==> final(self).words@[i] == old(self).words@[i])
                && (secure ==> forall |i: int| start <= i < start + len ==> final(self).words@[i] == 0u64)
            ),
            !freed ==> final(self).words@ == old(self).words@,
    {
        let total = self.words.len();
        if start < self.freeze_watermark || len == 0 || start > total || len > total - start {
            return false;
        }
        let mut k: usize = 0;
        while k < len
            invariant
                self.wf(),
                k <= len,
                total == self.words@.len(),
                start + len <= total,
                forall |w: int| start <= w < start + k ==> !self.free_map@[w],
            decreases len - k,
        {
            if self.free_map[start + k] {
                return false;
            }
            k = k + 1;
        }
        let cand = FreeBlock { start, len };
        assert(spec_disjoint_from_all(cand, self.free_lists@)) by {
            assert forall |b: int, i: int|
                0 <= b < self.free_lists@.len() && 0 <= i < self.free_lists@[b]@.len()
                implies spec_disjoint(cand, self.free_lists@[b]@[i])
            by {
                let blk = self.free_lists@[b]@[i];
                if !(cand.start + cand.len <= blk.start || blk.start + blk.len <= cand.start) {
                    let w = if cand.start >= blk.start { cand.start } else { blk.start };
                    assert(cand.start <= w && w < cand.start + cand.len);
                    assert(blk.start <= w && w < blk.start + blk.len);
                    assert(self.free_map@[w as int]);
                    assert(!self.free_map@[w as int]);
                }
            };
        };
        self.free_words(start, len, secure);
        true
    }

    /// Cryptographic / secure wipe of the entire arena (used after `secure_vacuum`).
    pub fn secure_scrub_all(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).freeze_watermark == 0,
            final(self).words@.len() == old(self).words@.len(),
            forall |i: int| 0 <= i < final(self).words@.len() ==> final(self).words@[i] == 0u64,
    {
        let total = self.words.len();
        let mut i: usize = 0;
        while i < total
            invariant
                i <= total,
                total == self.words@.len(),
                total == self.free_map@.len(),
                total == old(self).words@.len(),
                forall |k: int| 0 <= k < i ==> self.words@[k] == 0u64,
            decreases total - i,
        {
            self.words.set(i, 0u64);
            self.free_map.set(i, false);
            i = i + 1;
        }
        self.freeze_watermark = 0;
        let mut b: usize = 0;
        while b < NUM_FREE_CLASSES
            invariant
                b <= NUM_FREE_CLASSES,
                self.free_lists@.len() == NUM_FREE_CLASSES,
                forall |j: int| 0 <= j < b ==> self.free_lists@[j]@.len() == 0,
            decreases NUM_FREE_CLASSES - b,
        {
            self.free_lists.set(b, Vec::new());
            b = b + 1;
        }
    }
}

} // verus!
