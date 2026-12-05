use vstd::prelude::*;

verus! {

// ============================================================================
// Verus-Verified Roaring Bitmap Index for Low-Cardinality Attributes (M4.2)
// ============================================================================

pub const ROARING_ARRAY_MAX: usize = 4096usize;
pub const ROARING_BITMAP_WORDS: usize = 1024usize;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RoaringContainer {
    Array(Vec<u16>),
    Bitmap(Vec<u64>), // Always 1024 u64 words (65,536 bits)
}

impl RoaringContainer {
    pub closed spec fn wf(&self) -> bool {
        match self {
            RoaringContainer::Array(a) => a@.len() <= ROARING_ARRAY_MAX,
            RoaringContainer::Bitmap(w) => w@.len() == ROARING_BITMAP_WORDS,
        }
    }

    pub fn new_bitmap_from_array(arr: &[u16]) -> (c: Self)
        ensures c.wf(),
    {
        let mut words: Vec<u64> = Vec::with_capacity(ROARING_BITMAP_WORDS);
        let mut k: usize = 0;
        while k < ROARING_BITMAP_WORDS
            invariant
                0 <= k <= ROARING_BITMAP_WORDS,
                words@.len() == k,
            decreases ROARING_BITMAP_WORDS - k,
        {
            words.push(0u64);
            k = k + 1;
        }
        let mut i: usize = 0;
        while i < arr.len()
            invariant
                0 <= i <= arr@.len(),
                words@.len() == ROARING_BITMAP_WORDS,
            decreases arr@.len() - i,
        {
            let v = arr[i];
            let widx = (v >> 6u16) as usize;
            let bit = (v & 63u16) as u64;
            proof {
                assert(((v >> 6u16) as usize) < 1024usize) by (bit_vector);
                assert(((v & 63u16) as u64) < 64u64) by (bit_vector);
            }
            words[widx] = words[widx] | (1u64 << bit);
            i = i + 1;
        }
        RoaringContainer::Bitmap(words)
    }

    pub fn contains_u16(&self, lo: u16) -> bool
        requires self.wf(),
    {
        match self {
            RoaringContainer::Array(arr) => {
                let mut l: usize = 0;
                let mut r: usize = arr.len();
                while l < r
                    invariant
                        0 <= l <= r <= arr@.len(),
                    decreases r - l,
                {
                    let mid = l + (r - l) / 2;
                    let mv = arr[mid];
                    if mv == lo {
                        return true;
                    } else if mv < lo {
                        l = mid + 1;
                    } else {
                        r = mid;
                    }
                }
                false
            }
            RoaringContainer::Bitmap(words) => {
                let widx = (lo >> 6u16) as usize;
                let bit = (lo & 63u16) as u64;
                proof {
                    assert(((lo >> 6u16) as usize) < 1024usize) by (bit_vector);
                    assert(((lo & 63u16) as u64) < 64u64) by (bit_vector);
                }
                ((words[widx] >> bit) & 1u64) != 0u64
            }
        }
    }

    pub fn insert_u16(&mut self, lo: u16) -> bool
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut inserted = false;
        let mut promote: Option<Vec<u16>> = None;
        match self {
            RoaringContainer::Array(arr) => {
                let mut l: usize = 0;
                let mut r: usize = arr.len();
                let mut found = false;
                while l < r
                    invariant
                        0 <= l <= r <= arr@.len(),
                    decreases r - l,
                {
                    let mid = l + (r - l) / 2;
                    let mv = arr[mid];
                    if mv == lo {
                        found = true;
                        break;
                    } else if mv < lo {
                        l = mid + 1;
                    } else {
                        r = mid;
                    }
                }
                if !found {
                    if arr.len() < ROARING_ARRAY_MAX {
                        arr.insert(l, lo);
                        inserted = true;
                    } else {
                        let mut copy: Vec<u16> = Vec::with_capacity(arr.len() + 1);
                        let mut i: usize = 0;
                        while i < arr.len()
                            invariant 0 <= i <= arr@.len(),
                            decreases arr@.len() - i,
                        {
                            copy.push(arr[i]);
                            i = i + 1;
                        }
                        copy.push(lo);
                        promote = Some(copy);
                        inserted = true;
                    }
                }
            }
            RoaringContainer::Bitmap(words) => {
                let widx = (lo >> 6u16) as usize;
                let bit = (lo & 63u16) as u64;
                proof {
                    assert(((lo >> 6u16) as usize) < 1024usize) by (bit_vector);
                    assert(((lo & 63u16) as u64) < 64u64) by (bit_vector);
                }
                let mask = 1u64 << bit;
                let prev = words[widx];
                if (prev & mask) == 0u64 {
                    words[widx] = prev | mask;
                    inserted = true;
                }
            }
        }
        if let Some(arr) = promote {
            *self = Self::new_bitmap_from_array(arr.as_slice());
        }
        inserted
    }

    pub fn remove_u16(&mut self, lo: u16) -> (res: (bool, bool))
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut removed = false;
        let mut empty = false;
        match self {
            RoaringContainer::Array(arr) => {
                let mut l: usize = 0;
                let mut r: usize = arr.len();
                while l < r
                    invariant_except_break
                        0 <= l <= r <= arr@.len(),
                    invariant
                        arr@.len() <= ROARING_ARRAY_MAX,
                    ensures
                        arr@.len() <= ROARING_ARRAY_MAX,
                    decreases r - l,
                {
                    let mid = l + (r - l) / 2;
                    let mv = arr[mid];
                    if mv == lo {
                        arr.remove(mid);
                        removed = true;
                        empty = arr.is_empty();
                        break;
                    } else if mv < lo {
                        l = mid + 1;
                    } else {
                        r = mid;
                    }
                }
            }
            RoaringContainer::Bitmap(words) => {
                let widx = (lo >> 6u16) as usize;
                let bit = (lo & 63u16) as u64;
                proof {
                    assert(((lo >> 6u16) as usize) < 1024usize) by (bit_vector);
                    assert(((lo & 63u16) as u64) < 64u64) by (bit_vector);
                }
                let mask = 1u64 << bit;
                let prev = words[widx];
                if (prev & mask) != 0u64 {
                    words[widx] = prev & !mask;
                    removed = true;
                }
            }
        }
        (removed, empty)
    }

    pub fn count(&self) -> usize
        requires self.wf(),
    {
        match self {
            RoaringContainer::Array(arr) => arr.len(),
            RoaringContainer::Bitmap(words) => {
                let mut tot: usize = 0;
                let mut i: usize = 0;
                while i < ROARING_BITMAP_WORDS
                    invariant
                        0 <= i <= ROARING_BITMAP_WORDS,
                        words@.len() == ROARING_BITMAP_WORDS,
                        tot <= i * 64usize,
                    decreases ROARING_BITMAP_WORDS - i,
                {
                    tot = tot + popcount_u64(words[i]);
                    i = i + 1;
                }
                tot
            }
        }
    }
}

fn popcount_u64(x: u64) -> (c: usize)
    ensures c <= 64usize,
{
    let mut v = x;
    let mut cnt: usize = 0;
    let mut step: usize = 0;
    while step < 64 && v != 0u64
        invariant
            0 <= step <= 64,
            cnt <= step,
        decreases 64 - step,
    {
        if (v & 1u64) != 0u64 {
            cnt = cnt + 1;
        }
        v = v >> 1u64;
        step = step + 1;
    }
    cnt
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct RoaringBitmap {
    pub keys: Vec<u16>,
    pub containers: Vec<RoaringContainer>,
}

impl RoaringBitmap {
    pub closed spec fn wf(&self) -> bool {
        self.keys@.len() == self.containers@.len()
            && forall|i: int| 0 <= i < self.containers@.len() ==> (#[trigger] self.containers@[i]).wf()
    }

    pub fn new() -> (b: Self)
        ensures b.wf(),
    {
        RoaringBitmap {
            keys: Vec::new(),
            containers: Vec::new(),
        }
    }

    fn find_key(&self, hi: u16) -> (res: (bool, usize))
        requires self.wf(),
        ensures
            res.1 <= self.keys@.len(),
            res.0 ==> res.1 < self.keys@.len(),
    {
        let mut l: usize = 0;
        let mut r: usize = self.keys.len();
        while l < r
            invariant 0 <= l <= r <= self.keys@.len(),
            decreases r - l,
        {
            let mid = l + (r - l) / 2;
            let mk = self.keys[mid];
            if mk == hi {
                return (true, mid);
            } else if mk < hi {
                l = mid + 1;
            } else {
                r = mid;
            }
        }
        (false, l)
    }

    pub fn insert(&mut self, val: u32) -> bool
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let hi = (val >> 16u32) as u16;
        let lo = (val & 0xffffu32) as u16;
        let (found, idx) = self.find_key(hi);
        if found {
            return self.containers[idx].insert_u16(lo);
        }
        let mut arr: Vec<u16> = Vec::with_capacity(1);
        arr.push(lo);
        self.keys.insert(idx, hi);
        self.containers.insert(idx, RoaringContainer::Array(arr));
        true
    }

    pub fn remove(&mut self, val: u32) -> bool
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let hi = (val >> 16u32) as u16;
        let lo = (val & 0xffffu32) as u16;
        let (found, idx) = self.find_key(hi);
        if !found {
            return false;
        }
        let (removed, empty) = self.containers[idx].remove_u16(lo);
        if empty {
            self.keys.remove(idx);
            self.containers.remove(idx);
        }
        removed
    }

    #[inline]
    pub fn contains(&self, val: u32) -> bool
        requires self.wf(),
    {
        let hi = (val >> 16u32) as u16;
        let lo = (val & 0xffffu32) as u16;
        let (found, idx) = self.find_key(hi);
        if !found {
            return false;
        }
        self.containers[idx].contains_u16(lo)
    }

    pub fn cardinality(&self) -> usize
        requires self.wf(),
    {
        let mut tot: usize = 0;
        let mut i: usize = 0;
        while i < self.containers.len()
            invariant
                0 <= i <= self.containers@.len(),
                self.wf(),
            decreases self.containers@.len() - i,
        {
            let c = self.containers[i].count();
            if tot <= usize::MAX - c {
                tot = tot + c;
            } else {
                tot = usize::MAX;
            }
            i = i + 1;
        }
        tot
    }

    pub fn intersect(&self, other: &Self) -> (out: Self)
        requires
            self.wf(),
            other.wf(),
        ensures
            out.wf(),
    {
        let mut out = RoaringBitmap::new();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while i < self.keys.len() && j < other.keys.len()
            invariant
                0 <= i <= self.keys@.len(),
                0 <= j <= other.keys@.len(),
                self.wf(),
                other.wf(),
                out.wf(),
            decreases (self.keys@.len() - i) + (other.keys@.len() - j),
        {
            let ka = self.keys[i];
            let kb = other.keys[j];
            if ka < kb {
                i = i + 1;
            } else if kb < ka {
                j = j + 1;
            } else {
                if let Some(c) = intersect_containers(&self.containers[i], &other.containers[j]) {
                    out.keys.push(ka);
                    out.containers.push(c);
                }
                i = i + 1;
                j = j + 1;
            }
        }
        out
    }

    pub fn to_vec_u32(&self) -> Vec<u32>
        requires self.wf(),
    {
        let mut out: Vec<u32> = Vec::new();
        let mut i: usize = 0;
        while i < self.keys.len()
            invariant
                0 <= i <= self.keys@.len(),
                self.wf(),
            decreases self.keys@.len() - i,
        {
            let hi = (self.keys[i] as u32) << 16u32;
            match &self.containers[i] {
                RoaringContainer::Array(arr) => {
                    let mut k: usize = 0;
                    while k < arr.len()
                        invariant 0 <= k <= arr@.len(),
                        decreases arr@.len() - k,
                    {
                        out.push(hi | (arr[k] as u32));
                        k = k + 1;
                    }
                }
                RoaringContainer::Bitmap(words) => {
                    let mut w: usize = 0;
                    while w < ROARING_BITMAP_WORDS
                        invariant
                            0 <= w <= ROARING_BITMAP_WORDS,
                            words@.len() == ROARING_BITMAP_WORDS,
                        decreases ROARING_BITMAP_WORDS - w,
                    {
                        let mut word = words[w];
                        let base = hi | ((w as u32) << 6u32);
                        let mut b: u32 = 0u32;
                        while b < 64u32 && word != 0u64
                            invariant 0 <= b <= 64u32,
                            decreases 64u32 - b,
                        {
                            if (word & 1u64) != 0u64 {
                                out.push(base | b);
                            }
                            word = word >> 1u64;
                            b = b + 1u32;
                        }
                        w = w + 1;
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

fn intersect_containers(a: &RoaringContainer, b: &RoaringContainer) -> (res: Option<RoaringContainer>)
    requires
        a.wf(),
        b.wf(),
    ensures
        match res {
            Some(c) => c.wf(),
            None => true,
        },
{
    match (a, b) {
        (RoaringContainer::Array(aa), RoaringContainer::Array(ba)) => {
            let mut res_arr: Vec<u16> = Vec::new();
            let mut i: usize = 0;
            let mut j: usize = 0;
            while i < aa.len() && j < ba.len()
                invariant
                    0 <= i <= aa@.len(),
                    0 <= j <= ba@.len(),
                    aa@.len() <= ROARING_ARRAY_MAX,
                    res_arr@.len() <= i,
                decreases (aa@.len() - i) + (ba@.len() - j),
            {
                let x = aa[i];
                let y = ba[j];
                if x < y {
                    i = i + 1;
                } else if y < x {
                    j = j + 1;
                } else {
                    res_arr.push(x);
                    i = i + 1;
                    j = j + 1;
                }
            }
            if res_arr.is_empty() {
                None
            } else {
                Some(RoaringContainer::Array(res_arr))
            }
        }
        (RoaringContainer::Array(aa), RoaringContainer::Bitmap(_)) => {
            let mut res_arr: Vec<u16> = Vec::new();
            let mut i: usize = 0;
            while i < aa.len()
                invariant
                    0 <= i <= aa@.len(),
                    aa@.len() <= ROARING_ARRAY_MAX,
                    res_arr@.len() <= i,
                    b.wf(),
                decreases aa@.len() - i,
            {
                if b.contains_u16(aa[i]) {
                    res_arr.push(aa[i]);
                }
                i = i + 1;
            }
            if res_arr.is_empty() {
                None
            } else {
                Some(RoaringContainer::Array(res_arr))
            }
        }
        (RoaringContainer::Bitmap(_), RoaringContainer::Array(ba)) => {
            let mut res_arr: Vec<u16> = Vec::new();
            let mut i: usize = 0;
            while i < ba.len()
                invariant
                    0 <= i <= ba@.len(),
                    ba@.len() <= ROARING_ARRAY_MAX,
                    res_arr@.len() <= i,
                    a.wf(),
                decreases ba@.len() - i,
            {
                if a.contains_u16(ba[i]) {
                    res_arr.push(ba[i]);
                }
                i = i + 1;
            }
            if res_arr.is_empty() {
                None
            } else {
                Some(RoaringContainer::Array(res_arr))
            }
        }
        (RoaringContainer::Bitmap(wa), RoaringContainer::Bitmap(wb)) => {
            let mut words: Vec<u64> = Vec::with_capacity(ROARING_BITMAP_WORDS);
            let mut any_nonzero = false;
            let mut i: usize = 0;
            while i < ROARING_BITMAP_WORDS
                invariant
                    0 <= i <= ROARING_BITMAP_WORDS,
                    wa@.len() == ROARING_BITMAP_WORDS,
                    wb@.len() == ROARING_BITMAP_WORDS,
                    words@.len() == i,
                decreases ROARING_BITMAP_WORDS - i,
            {
                let w = wa[i] & wb[i];
                if w != 0u64 {
                    any_nonzero = true;
                }
                words.push(w);
                i = i + 1;
            }
            if any_nonzero {
                Some(RoaringContainer::Bitmap(words))
            } else {
                None
            }
        }
    }
}

} // verus!
