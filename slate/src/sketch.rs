use vstd::prelude::*;

verus! {

// ============================================================================
// Verus-Verified HyperLogLog (64 registers) & Equi-Depth Histograms (M5.1)
// ============================================================================

pub const HLL_M: usize = 64usize;
pub const HLL_MAX_RHO: u8 = 59u8;
pub const TWO_POW_59: u128 = 576_460_752_303_423_488u128;
pub const MAX_HIST_BUCKETS: usize = 16usize;

/// 64 * ln(64 / z) rounded for z in 1..=64 (linear counting small-range table).
pub fn linear_count_64(zero_regs: usize) -> (est: u64)
    requires 1 <= zero_regs <= HLL_M,
{
    let table: [u16; 64] = [
        266, 222, 196, 177, 163, 151, 142, 133,
        125, 119, 113, 107, 102, 97, 93, 89,
        85, 81, 78, 74, 71, 68, 65, 63,
        60, 58, 55, 53, 51, 49, 47, 44,
        42, 41, 39, 37, 35, 33, 32, 30,
        29, 27, 26, 24, 23, 21, 20, 18,
        17, 16, 15, 13, 12, 11, 10, 9,
        7, 6, 5, 4, 3, 2, 1, 0,
    ];
    table[zero_regs - 1] as u64
}

/// Fast verified 64-bit mixing hash (SplitMix64) for HyperLogLog.
pub fn splitmix64_verified(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15u64);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
    z ^ (z >> 31)
}

pub fn hash_bytes_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325u64 ^ (bytes.len() as u64);
    let mut i: usize = 0;
    while i < bytes.len()
        invariant 0 <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    {
        h = (h ^ (bytes[i] as u64)).wrapping_mul(0x0000_0100_0000_01B3u64);
        i = i + 1;
    }
    splitmix64_verified(h)
}

pub fn rho_58(w: u64) -> (r: u8)
    ensures 1 <= r <= HLL_MAX_RHO,
{
    let mut x = w;
    let mut r: u8 = 1u8;
    let mut steps: usize = 0usize;
    while steps < 58 && (x & 1u64) == 0u64
        invariant
            0 <= steps <= 58,
            r as int == steps as int + 1,
        decreases 58 - steps,
    {
        x = x >> 1u64;
        r = r + 1u8;
        steps = steps + 1;
    }
    r
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HyperLogLog64 {
    pub regs: Vec<u8>,
}

impl HyperLogLog64 {
    pub closed spec fn wf(&self) -> bool {
        self.regs@.len() == HLL_M
        && (forall |i: int| 0 <= i < HLL_M ==> self.regs@[i] <= HLL_MAX_RHO)
    }

    pub fn new() -> (h: Self)
        ensures h.wf(),
    {
        let mut regs: Vec<u8> = Vec::with_capacity(HLL_M);
        let mut i: usize = 0;
        while i < HLL_M
            invariant
                0 <= i <= HLL_M,
                regs@.len() == i,
                forall |j: int| 0 <= j < i ==> regs@[j] <= HLL_MAX_RHO,
            decreases HLL_M - i,
        {
            regs.push(0u8);
            i = i + 1;
        }
        Self { regs }
    }

    pub fn observe_hash(&mut self, hash: u64)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let idx = (hash & 63u64) as usize;
        proof {
            assert(((hash & 63u64) as usize) < 64usize) by (bit_vector);
        }
        let r = rho_58(hash >> 6u64);
        if r > self.regs[idx] {
            self.regs[idx] = r;
        }
    }

    pub fn observe_u64(&mut self, v: u64)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let h = splitmix64_verified(v);
        self.observe_hash(h);
    }

    pub fn observe_bytes(&mut self, b: &[u8])
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let h = hash_bytes_64(b);
        self.observe_hash(h);
    }

    pub fn merge(&mut self, other: &Self)
        requires old(self).wf(), other.wf(),
        ensures final(self).wf(),
    {
        let mut i: usize = 0;
        while i < HLL_M
            invariant
                0 <= i <= HLL_M,
                self.regs@.len() == HLL_M,
                other.regs@.len() == HLL_M,
                forall |j: int| 0 <= j < HLL_M ==> self.regs@[j] <= HLL_MAX_RHO,
                forall |j: int| 0 <= j < HLL_M ==> other.regs@[j] <= HLL_MAX_RHO,
            decreases HLL_M - i,
        {
            let ov = other.regs[i];
            if ov > self.regs[i] {
                self.regs[i] = ov;
            }
            i = i + 1;
        }
    }

    pub fn estimate_ndv(&self) -> u64
        requires self.wf(),
    {
        let mut sum_scaled: u128 = 0u128;
        let mut zeros: usize = 0usize;
        let mut i: usize = 0usize;
        while i < HLL_M
            invariant
                0 <= i <= HLL_M,
                0 <= zeros <= i,
                self.regs@.len() == HLL_M,
                forall |j: int| 0 <= j < HLL_M ==> self.regs@[j] <= HLL_MAX_RHO,
                sum_scaled >= i as u128,
                sum_scaled <= (i as u128) * TWO_POW_59,
            decreases HLL_M - i,
        {
            let r = self.regs[i];
            if r == 0u8 {
                zeros = zeros + 1;
            }
            let shift = (HLL_MAX_RHO - r) as u128;
            let term = 1u128 << shift;
            proof {
                assert(shift <= 59u128);
                assert((1u128 << shift) >= 1u128) by (bit_vector)
                    requires shift <= 59u128;
                assert((1u128 << shift) <= 576_460_752_303_423_488u128) by (bit_vector)
                    requires shift <= 59u128;
            }
            sum_scaled = sum_scaled + term;
            i = i + 1;
        }
        // alpha_64 = 0.709; m^2 = 4096
        // E = (709 * 4096 * 2^59) / (1000 * sum_scaled)
        let num: u128 = 709u128 * 4096u128 * TWO_POW_59;
        let den: u128 = 1000u128 * sum_scaled;
        proof {
            assert(sum_scaled >= 64u128);
            assert(den >= 64000u128);
        }
        let est128 = num / den;
        let raw_est: u64 = if est128 > (u64::MAX as u128) {
            u64::MAX
        } else {
            est128 as u64
        };
        if zeros > 0 && raw_est <= 160u64 {
            let lc = linear_count_64(zeros);
            if lc == 0u64 { 1u64 } else { lc }
        } else {
            if raw_est == 0u64 { 1u64 } else { raw_est }
        }
    }
}

pub fn cmp_key16_bytes(a: &[u8; 16], b: &[u8; 16]) -> (ord: i8)
    ensures ord == -1 || ord == 0 || ord == 1,
{
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16,
        decreases 16 - i,
    {
        if a[i] < b[i] {
            return -1;
        } else if a[i] > b[i] {
            return 1;
        }
        i = i + 1;
    }
    0
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EquiDepthHist {
    /// Bucket upper bounds (sorted, len == counts.len()).
    pub lo_bound: [u8; 16],
    pub hi_bounds: Vec<[u8; 16]>,
    pub counts: Vec<u64>,
    pub total_rows: u64,
}

impl EquiDepthHist {
    pub closed spec fn wf(&self) -> bool {
        self.hi_bounds@.len() == self.counts@.len()
        && self.counts@.len() <= MAX_HIST_BUCKETS
    }

    pub fn empty() -> (h: Self)
        ensures h.wf(),
    {
        Self {
            lo_bound: [0u8; 16],
            hi_bounds: Vec::new(),
            counts: Vec::new(),
            total_rows: 0u64,
        }
    }

    /// Build up to 16 equi-depth buckets from a sorted slice of 16-byte collation keys.
    pub fn build_from_sorted(keys: &[[u8; 16]]) -> (h: Self)
        ensures h.wf(),
    {
        let n = keys.len();
        if n == 0 {
            return Self::empty();
        }
        let lo_bound = keys[0];
        let nb: usize = if n < MAX_HIST_BUCKETS { n } else { MAX_HIST_BUCKETS };
        let mut hi_bounds: Vec<[u8; 16]> = Vec::with_capacity(nb);
        let mut counts: Vec<u64> = Vec::with_capacity(nb);

        let mut b: usize = 0;
        let mut start: usize = 0;
        let mut rem_rows: usize = n;
        while b < nb
            invariant
                0 <= b <= nb <= MAX_HIST_BUCKETS,
                n > 0,
                nb <= n,
                keys@.len() == n,
                start + rem_rows == n,
                b < nb ==> rem_rows >= nb - b,
                hi_bounds@.len() == b,
                counts@.len() == b,
            decreases nb - b,
        {
            let rem_b = nb - b;
            let cnt = rem_rows / rem_b;
            proof {
                assert(rem_b >= 1);
                assert(cnt >= 1 && cnt <= rem_rows) by (nonlinear_arith)
                    requires rem_b >= 1, rem_rows >= rem_b, cnt == rem_rows / rem_b;
                if rem_b > 1 {
                    assert(rem_rows - cnt >= rem_b - 1) by (nonlinear_arith)
                        requires rem_b > 1, rem_rows >= rem_b, cnt == rem_rows / rem_b;
                }
            }
            let end = start + cnt;
            let cidx = end - 1;
            hi_bounds.push(keys[cidx]);
            counts.push(cnt as u64);
            start = end;
            rem_rows = rem_rows - cnt;
            b = b + 1;
        }
        Self {
            lo_bound,
            hi_bounds,
            counts,
            total_rows: n as u64,
        }
    }

    pub fn estimate_range(&self, lo: &[u8; 16], hi: &[u8; 16]) -> u64
        requires self.wf(),
    {
        if self.total_rows == 0 || self.counts.is_empty() {
            return 0u64;
        }
        if cmp_key16_bytes(hi, &self.lo_bound) < 0 {
            return 0u64;
        }
        let n = self.counts.len();
        if cmp_key16_bytes(lo, &self.hi_bounds[n - 1]) > 0 {
            return 0u64;
        }
        let mut est: u64 = 0u64;
        let mut prev_hi = self.lo_bound;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n <= MAX_HIST_BUCKETS,
                self.hi_bounds@.len() == n,
                self.counts@.len() == n,
            decreases n - i,
        {
            let bhi = self.hi_bounds[i];
            let cnt = self.counts[i];
            let blo = prev_hi;
            // Bucket [blo, bhi] overlaps [lo, hi] iff blo <= hi && bhi >= lo
            if cmp_key16_bytes(&blo, hi) <= 0 && cmp_key16_bytes(&bhi, lo) >= 0 {
                // Full containment vs partial boundary overlap
                if cmp_key16_bytes(&blo, lo) >= 0 && cmp_key16_bytes(&bhi, hi) <= 0 {
                    est = est.saturating_add(cnt);
                } else {
                    let half = (cnt / 2u64).max(1u64);
                    est = est.saturating_add(half);
                }
            }
            prev_hi = bhi;
            i = i + 1;
        }
        if est == 0u64 { 1u64 } else { est.min(self.total_rows) }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AttrSketch {
    pub hll_e: HyperLogLog64,
    pub hll_v: HyperLogLog64,
    pub hist_v: EquiDepthHist,
    pub total_rows: u64,
}

impl AttrSketch {
    pub closed spec fn wf(&self) -> bool {
        self.hll_e.wf() && self.hll_v.wf() && self.hist_v.wf()
    }

    pub fn new() -> (s: Self)
        ensures s.wf(),
    {
        Self {
            hll_e: HyperLogLog64::new(),
            hll_v: HyperLogLog64::new(),
            hist_v: EquiDepthHist::empty(),
            total_rows: 0u64,
        }
    }

    pub fn estimate_eq_v(&self) -> u64
        requires self.wf(),
    {
        if self.total_rows == 0 {
            return 0u64;
        }
        let ndv = self.hll_v.estimate_ndv().max(1u64);
        let avg = self.total_rows / ndv;
        if avg == 0u64 { 1u64 } else { avg }
    }

    pub fn estimate_range_v(&self, lo: &[u8; 16], hi: &[u8; 16]) -> u64
        requires self.wf(),
    {
        self.hist_v.estimate_range(lo, hi)
    }
}

} // verus!
