use vstd::prelude::*;
use std::collections::BTreeMap;
use std::ops::Bound;

verus! {

pub const LONG_KEY_MIN_LEN: usize = 15usize;

/// Verified common prefix length between two byte slices (capped at `u16::MAX`).
pub fn common_prefix_len(a: &[u8], b: &[u8]) -> (n: usize)
    ensures
        n <= a@.len(),
        n <= b@.len(),
        n <= 65535usize,
        forall |i: int| 0 <= i < n ==> a@[i] == b@[i],
{
    let min_ab = if a.len() < b.len() { a.len() } else { b.len() };
    let cap = if min_ab < 65535usize { min_ab } else { 65535usize };
    let mut i: usize = 0usize;
    while i < cap && a[i] == b[i]
        invariant
            0 <= i <= cap,
            cap <= a@.len(),
            cap <= b@.len(),
            cap <= 65535usize,
            forall |j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases cap - i,
    {
        i = i + 1;
    }
    i
}

/// Verified prefix match predicate.
pub fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> (res: bool)
    ensures
        res <==> (haystack@.len() >= prefix@.len()
            && forall |i: int| 0 <= i < prefix@.len() ==> haystack@[i] == prefix@[i]),
{
    if haystack.len() < prefix.len() {
        return false;
    }
    let pn = prefix.len();
    let mut i: usize = 0usize;
    while i < pn
        invariant
            0 <= i <= pn,
            pn <= haystack@.len(),
            pn == prefix@.len(),
            forall |j: int| 0 <= j < i ==> haystack@[j] == prefix@[j],
        decreases pn - i,
    {
        if haystack[i] != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

} // verus!

/// Full-key sorted index for `Str`/`Bin` values whose byte length > 14 (i.e., keys that
/// saturate `CollationKey16`'s 14-byte inline prefix), enabling exact `O(log N + K)`
/// lexicographical prefix & range scans over deep S3/POSIX paths without prefix collisions.
///
/// Key ordering: `(aid, rank, full_bytes, eid) -> val_raw`.
/// Persisted in `Manifest` (`SLLPK1`) using sorted front-prefix compression.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LongKeyIndex {
    pub entries: BTreeMap<(u32, u8, Vec<u8>, u64), u64>,
}

impl LongKeyIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn insert(&mut self, aid: u32, rank: u8, bytes: Vec<u8>, eid: u64, val_raw: u64) {
        if bytes.len() >= LONG_KEY_MIN_LEN {
            self.entries.insert((aid, rank, bytes, eid), val_raw);
        }
    }

    pub fn remove(&mut self, aid: u32, rank: u8, bytes: &[u8], eid: u64) {
        if bytes.len() >= LONG_KEY_MIN_LEN {
            // Look up via range or owned key
            let k = (aid, rank, bytes.to_vec(), eid);
            self.entries.remove(&k);
        }
    }

    pub fn remove_entity(&mut self, eid: u64) {
        self.entries.retain(|k, _| k.3 != eid);
    }

    /// Exact `O(log N + K)` lexicographical prefix scan for `prefix.len() >= 15`.
    /// Returns `(eid, val_raw, full_bytes)` in exact UTF-8/byte lexicographical order.
    pub fn scan_prefix(
        &self,
        aid: u32,
        rank: u8,
        prefix: &[u8],
        limit: usize,
    ) -> Vec<(u64, u64, Vec<u8>)> {
        let mut out = Vec::new();
        if self.entries.is_empty() || limit == 0 {
            return out;
        }
        let start_key = (aid, rank, prefix.to_vec(), 0u64);
        for ((k_aid, k_rank, k_bytes, k_eid), &val_raw) in
            self.entries.range((Bound::Included(&start_key), Bound::Unbounded))
        {
            if *k_aid != aid || *k_rank != rank || !bytes_starts_with(k_bytes, prefix) {
                break;
            }
            out.push((*k_eid, val_raw, k_bytes.clone()));
            if out.len() >= limit {
                break;
            }
        }
        out
    }

    /// Exact `O(log N + K)` lexicographical range scan between full byte bounds.
    pub fn scan_range_full(
        &self,
        aid: u32,
        rank: u8,
        lo_bytes: Option<(&[u8], bool)>,
        hi_bytes: Option<(&[u8], bool)>,
    ) -> Vec<(u64, u64)> {
        let mut out = Vec::new();
        if self.entries.is_empty() {
            return out;
        }
        let start_bound = match lo_bytes {
            Some((b, true)) => Bound::Included((aid, rank, b.to_vec(), 0u64)),
            Some((b, false)) => Bound::Excluded((aid, rank, b.to_vec(), u64::MAX)),
            None => Bound::Included((aid, rank, Vec::new(), 0u64)),
        };
        for ((k_aid, k_rank, k_bytes, k_eid), &val_raw) in
            self.entries.range((start_bound, Bound::Unbounded))
        {
            if *k_aid != aid || *k_rank != rank {
                break;
            }
            if let Some((hi, inc)) = hi_bytes {
                let cmp = k_bytes.as_slice().cmp(hi);
                if (inc && cmp == std::cmp::Ordering::Greater)
                    || (!inc && cmp != std::cmp::Ordering::Less)
                {
                    break;
                }
            }
            out.push((*k_eid, val_raw));
        }
        out
    }

    /// Front-prefix-compressed serialization (`SLLPK1` payload).
    pub fn encode_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        let mut prev_aid = u32::MAX;
        let mut prev_rank = u8::MAX;
        let mut prev_bytes: Vec<u8> = Vec::new();
        for ((aid, rank, bytes, eid), &val_raw) in &self.entries {
            let shared = if *aid == prev_aid && *rank == prev_rank {
                common_prefix_len(&prev_bytes, bytes)
            } else {
                0usize
            };
            let suffix = &bytes[shared..];
            out.extend_from_slice(&aid.to_le_bytes());
            out.push(*rank);
            out.extend_from_slice(&(shared as u16).to_le_bytes());
            out.extend_from_slice(&(suffix.len() as u32).to_le_bytes());
            out.extend_from_slice(suffix);
            out.extend_from_slice(&eid.to_le_bytes());
            out.extend_from_slice(&val_raw.to_le_bytes());
            prev_aid = *aid;
            prev_rank = *rank;
            prev_bytes.clear();
            prev_bytes.extend_from_slice(bytes);
        }
        out
    }

    pub fn decode_bytes(data: &[u8]) -> Option<Self> {
        if data.len() < 4 {
            return None;
        }
        let n = u32::from_le_bytes(data[0..4].try_into().ok()?) as usize;
        let mut off = 4usize;
        let mut idx = LongKeyIndex::new();
        let mut prev_bytes: Vec<u8> = Vec::new();
        for _ in 0..n {
            let aid = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?);
            off += 4;
            let rank = *data.get(off)?;
            off += 1;
            let shared = u16::from_le_bytes(data.get(off..off + 2)?.try_into().ok()?) as usize;
            off += 2;
            let slen = u32::from_le_bytes(data.get(off..off + 4)?.try_into().ok()?) as usize;
            off += 4;
            if shared > prev_bytes.len() {
                return None;
            }
            let suffix = data.get(off..off + slen)?;
            off += slen;
            let eid = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;
            let val_raw = u64::from_le_bytes(data.get(off..off + 8)?.try_into().ok()?);
            off += 8;

            let mut full = Vec::with_capacity(shared + slen);
            full.extend_from_slice(&prev_bytes[..shared]);
            full.extend_from_slice(suffix);
            idx.entries.insert((aid, rank, full.clone(), eid), val_raw);
            prev_bytes = full;
        }
        if off != data.len() {
            return None;
        }
        Some(idx)
    }
}
