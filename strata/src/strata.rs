use vstd::prelude::*;
use crate::val64::*;
use crate::arena::*;
use crate::hash::*;
use crate::node::*;
use crate::shape::*;
use crate::canon_key::*;
use crate::hamt::*;
use crate::vec_trie::*;
use crate::merkle::*;
use crate::wire::*;

verus! {

// ============================================================================
// High-Level STRATA Store & Value Handle API
// ============================================================================

/// A `StrataRef` identifies a value inside a `StrataStore`:
/// - Immediate values (`Nil`, `Bool`, `I48`, `F64`, `InlineStr`, `InlineBin`, `EmptyVec`, `EmptyMap`)
///   have `slot_base == 0` and are completely self-contained in `val`.
/// - Heap values (`Ref44`) store a 1-word root slot `slot_base` (allocated in the arena)
///   or a direct self-relative `Ref44` (`rel_words == 0` when `slot_base == node_addr`).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct StrataRef {
    pub slot_base: usize,
    pub val: Val64,
}

pub struct StrataStore {
    pub arena: Arena,
    pub syms: SymbolTable,
    pub shapes: ShapeCache,
    pub merkle_cache: MerkleCache,
}

fn shape_is_strictly_sorted(arena: &Arena, shape_addr: usize, count: usize) -> (ok: bool)
    requires
        arena.wf(),
        shape_addr + 2 + count <= arena.words@.len(),
    ensures
        ok ==> forall |i: int, j: int|
            0 <= i < j < count as int
            ==> #[trigger] arena.words@[shape_addr + 2 + i] < #[trigger] arena.words@[shape_addr + 2 + j],
{
    if count <= 1 { return true; }
    let alen = arena.len();
    let mut i: usize = 1;
    while i < count
        invariant
            arena.wf(),
            alen == arena.words@.len(),
            shape_addr + 2 + count <= alen && alen <= usize::MAX,
            1 <= i && i <= count,
            forall |a: int, b: int|
                0 <= a < b < i as int
                ==> #[trigger] arena.words@[shape_addr + 2 + a] < #[trigger] arena.words@[shape_addr + 2 + b],
        decreases count - i,
    {
        let prev = arena.read_word(shape_addr + 2 + (i - 1));
        let curr = arena.read_word(shape_addr + 2 + i);
        if prev >= curr {
            return false;
        }
        assert(forall |a: int| 0 <= a < i as int ==> #[trigger] arena.words@[shape_addr + 2 + a] < arena.words@[shape_addr + 2 + i]) by {
            assert(arena.words@[shape_addr + 2 + (i - 1) as int] < arena.words@[shape_addr + 2 + i]);
        };
        i = i + 1;
    }
    true
}

impl StrataStore {
    pub open spec fn wf(&self) -> bool {
        self.arena.wf() && self.syms.wf() && self.shapes.wf() && self.merkle_cache.wf()
    }

    pub fn new() -> (s: Self)
        ensures s.wf(),
    {
        StrataStore {
            arena: Arena::new(),
            syms: SymbolTable::new(),
            shapes: ShapeCache::new(),
            merkle_cache: MerkleCache::new(),
        }
    }

    /// Freeze all currently allocated arena words (persistent snapshot boundary).
    /// Subsequent mutations automatically use CoW for words `< freeze_watermark`
    /// while remaining O(1) in-place for newly allocated words `>= freeze_watermark`.
    pub fn freeze(&mut self)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).arena.freeze_watermark == final(self).arena.words@.len(),
    {
        self.arena.freeze();
    }

    pub fn is_frozen_addr(&self, addr: usize) -> bool
        requires self.wf(),
    {
        addr < self.arena.freeze_watermark
    }

    // ---- Immediate & Numeric Constructors ----

    pub fn nil() -> StrataRef {
        StrataRef { slot_base: 0, val: val_nil() }
    }

    pub fn bool(b: bool) -> StrataRef {
        StrataRef { slot_base: 0, val: val_bool(b) }
    }

    pub fn f64_bits(bits: u64) -> StrataRef {
        StrataRef { slot_base: 0, val: canonicalize_f64_bits(bits) }
    }

    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    pub fn f64(v: f64) -> StrataRef {
        StrataRef { slot_base: 0, val: canonicalize_f64_bits(v.to_bits()) }
    }

    pub fn int(&mut self, v: i64) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if v >= I48_MIN && v <= I48_MAX {
            return Some(StrataRef { slot_base: 0, val: encode_i48(v) });
        }
        if self.arena.len() > usize::MAX - 2 { return None; }
        let addr = self.arena.alloc_words(2);
        let alen = self.arena.len();
        assert(addr + 2 <= alen && alen <= usize::MAX);
        self.arena.write_word_mutable(addr, pack_header(KIND_I64, 0u8, 1u64));
        #[cfg_attr(verus_keep_ghost, verifier::truncate)]
        let vu = v as u64;
        self.arena.write_word_mutable(addr + 1, vu);
        let r = make_rel_ref(KIND_I64, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn uint(&mut self, v: u64) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 2 { return None; }
        let addr = self.arena.alloc_words(2);
        let alen = self.arena.len();
        assert(addr + 2 <= alen && alen <= usize::MAX);
        self.arena.write_word_mutable(addr, pack_header(KIND_U64, 0u8, 1u64));
        self.arena.write_word_mutable(addr + 1, v);
        let r = make_rel_ref(KIND_U64, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn dec128(&mut self, scale: u8, lo: u64, hi: u64) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 3 { return None; }
        let addr = self.arena.alloc_words(3);
        let alen = self.arena.len();
        assert(addr + 3 <= alen && alen <= usize::MAX);
        self.arena.write_word_mutable(addr, pack_header(KIND_DEC128, scale, 2u64));
        self.arena.write_word_mutable(addr + 1, lo);
        self.arena.write_word_mutable(addr + 2, hi);
        let r = make_rel_ref(KIND_DEC128, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn bigint(&mut self, negative: bool, limbs_le: &[u64]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if limbs_le.len() > 4096usize { return None; }
        let n = limbs_le.len();
        if self.arena.len() > usize::MAX - 1 - n { return None; }
        let addr = self.arena.alloc_words(1 + n);
        let alen = self.arena.len();
        let flag = if negative { 1u8 } else { 0u8 };
        self.arena.write_word_mutable(addr, pack_header(KIND_BIGINT, flag, n as u64));
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                self.arena.freeze_watermark <= addr,
                alen == self.arena.words@.len(),
                addr + 1 + n <= alen,
                n == limbs_le@.len(),
                i <= n,
            decreases n - i,
        {
            self.arena.write_word_mutable(addr + 1 + i, limbs_le[i]);
            i = i + 1;
        }
        let r = make_rel_ref(KIND_BIGINT, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn str_bytes(&mut self, bytes: &[u8]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if bytes.len() > 16777216usize { return None; }
        let wcount = words_for_bytes(bytes.len());
        if self.arena.len() > usize::MAX - 16 - wcount { return None; }
        let (b, v) = alloc_canonical_bytes(&mut self.arena, KIND_STR, bytes)?;
        Some(StrataRef { slot_base: b, val: v })
    }

    pub fn bin(&mut self, bytes: &[u8]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if bytes.len() > 16777216usize { return None; }
        let wcount = words_for_bytes(bytes.len());
        if self.arena.len() > usize::MAX - 16 - wcount { return None; }
        let (b, v) = alloc_canonical_bytes(&mut self.arena, KIND_BIN, bytes)?;
        Some(StrataRef { slot_base: b, val: v })
    }

    // ---- Collections: Vec, SliceView, Map, Record, Set, Variant, OrderedMap ----

    pub fn empty_vec() -> StrataRef {
        StrataRef { slot_base: 0, val: val_empty_vec() }
    }

    pub fn vec_len(&self, vref: StrataRef) -> (res: Option<u64>)
        requires self.wf(),
    {
        match val_tag(vref.val) {
            ValTag::EmptyVec => Some(0u64),
            ValTag::Ref44 => {
                if vref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(vref.val);
                let addr = resolve_rel_addr(vref.slot_base, rel, self.arena.len(), false)?;
                if k == KIND_VEC {
                    let (_, tlen, _) = vec_read_meta(&self.arena, addr)?;
                    Some(tlen)
                } else if k == KIND_SLICE_VIEW {
                    let (sk, _, _, slen) = slice_view_read_meta(&self.arena, addr)?;
                    if sk == KIND_VEC { Some(slen) } else { None }
                } else {
                    None
                }
            },
            _ => None,
        }
    }

    pub fn vec_get(&self, vref: StrataRef, idx: u64) -> (res: Option<StrataRef>)
        requires self.wf(),
    {
        match val_tag(vref.val) {
            ValTag::Ref44 => {
                if vref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(vref.val);
                let addr = resolve_rel_addr(vref.slot_base, rel, self.arena.len(), false)?;
                if k == KIND_VEC {
                    let (es, ev) = vec_get(&self.arena, addr, idx)?;
                    Some(StrataRef { slot_base: es, val: ev })
                } else if k == KIND_SLICE_VIEW {
                    let (es, ev) = slice_view_get_vec(&self.arena, addr, idx)?;
                    Some(StrataRef { slot_base: es, val: ev })
                } else {
                    None
                }
            },
            _ => None,
        }
    }

    pub fn vec_push(&mut self, vref: StrataRef, elem: StrataRef) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 1024 { return None; }
        if val_tag(elem.val) == ValTag::Ref44 && elem.slot_base >= self.arena.len() {
            return None;
        }
        match val_tag(vref.val) {
            ValTag::EmptyVec => {
                let new_addr = vec_alloc_single(&mut self.arena, elem.slot_base, elem.val)?;
                let r = make_rel_ref(KIND_VEC, new_addr, new_addr)?;
                Some(StrataRef { slot_base: new_addr, val: r })
            },
            ValTag::Ref44 => {
                if vref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(vref.val);
                if k != KIND_VEC { return None; }
                let addr = resolve_rel_addr(vref.slot_base, rel, self.arena.len(), false)?;
                let new_addr = vec_push(&mut self.arena, addr, elem.slot_base, elem.val, false)?;
                let r = make_rel_ref(KIND_VEC, new_addr, new_addr)?;
                Some(StrataRef { slot_base: new_addr, val: r })
            },
            _ => None,
        }
    }

    pub fn vec_from_slice(&mut self, items: &[StrataRef]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let n = items.len();
        if n == 0 {
            return Some(StrataStore::empty_vec());
        }
        if n > 1048576 || self.arena.len() > usize::MAX / 2 {
            return None;
        }
        let alen = self.arena.len();
        let mut pairs: Vec<(usize, Val64)> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                alen == self.arena.words@.len(),
                n == items@.len(),
                i <= n,
                pairs@.len() == i,
                forall |k: int| 0 <= k < pairs@.len() ==> (
                    (spec_val_tag(pairs@[k].1.raw) != ValTag::Ref44 ==> pairs@[k].0 == 0)
                    && (spec_val_tag(pairs@[k].1.raw) == ValTag::Ref44 ==> pairs@[k].0 < alen)
                ),
            decreases n - i,
        {
            let el = items[i];
            match val_tag(el.val) {
                ValTag::Ref44 => {
                    if el.slot_base >= alen { return None; }
                    pairs.push((el.slot_base, el.val));
                },
                _ => {
                    pairs.push((0usize, el.val));
                },
            }
            i = i + 1;
        }
        let root_addr = vec_from_slice(&mut self.arena, pairs.as_slice())?;
        let r = make_rel_ref(KIND_VEC, root_addr, root_addr)?;
        Some(StrataRef { slot_base: root_addr, val: r })
    }

    pub fn vec_set(&mut self, vref: StrataRef, idx: u64, elem: StrataRef) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 1024 { return None; }
        if val_tag(elem.val) == ValTag::Ref44 && elem.slot_base >= self.arena.len() {
            return None;
        }
        match val_tag(vref.val) {
            ValTag::Ref44 => {
                if vref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(vref.val);
                if k != KIND_VEC { return None; }
                let addr = resolve_rel_addr(vref.slot_base, rel, self.arena.len(), false)?;
                let (depth, _, _) = vec_read_meta(&self.arena, addr)?;
                let new_addr = vec_set(&mut self.arena, addr, idx, elem.slot_base, elem.val, depth)?;
                let r = make_rel_ref(KIND_VEC, new_addr, new_addr)?;
                Some(StrataRef { slot_base: new_addr, val: r })
            },
            _ => None,
        }
    }

    pub fn vec_pop(&mut self, vref: StrataRef, secure_scrub: bool) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 1024 { return None; }
        match val_tag(vref.val) {
            ValTag::Ref44 => {
                if vref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(vref.val);
                if k != KIND_VEC { return None; }
                let addr = resolve_rel_addr(vref.slot_base, rel, self.arena.len(), false)?;
                let (depth, _, _) = vec_read_meta(&self.arena, addr)?;
                match vec_pop(&mut self.arena, addr, depth, secure_scrub).ok()? {
                    Some(new_addr) => {
                        let r = make_rel_ref(KIND_VEC, new_addr, new_addr)?;
                        Some(StrataRef { slot_base: new_addr, val: r })
                    },
                    None => Some(Self::empty_vec()),
                }
            },
            _ => None,
        }
    }

    /// O(1) zero-copy slice view over Vec / Str / Bin / existing SliceView!
    pub fn slice(&mut self, target: StrataRef, start: u64, len: u64) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 16 { return None; }
        match val_tag(target.val) {
            ValTag::EmptyVec => {
                if start == 0 && len == 0 { Some(Self::empty_vec()) } else { None }
            },
            ValTag::InlineStr | ValTag::InlineBin => {
                let mut tmp = [0u8; 6];
                let blen = decode_inline_bytes(target.val, &mut tmp);
                if start > blen as u64 || len > (blen as u64) - start {
                    return None;
                }
                let s = start as usize;
                let l = len as usize;
                let mut sub: Vec<u8> = Vec::with_capacity(l);
                let mut i: usize = 0;
                while i < l
                    invariant i <= l && s + l <= 6 && sub@.len() == i,
                    decreases l - i,
                {
                    sub.push(tmp[s + i]);
                    i = i + 1;
                }
                let v = match val_tag(target.val) {
                    ValTag::InlineStr => encode_inline_str(sub.as_slice()),
                    _ => encode_inline_bin(sub.as_slice()),
                };
                Some(StrataRef { slot_base: 0, val: v })
            },
            ValTag::Ref44 => {
                if target.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(target.val);
                let addr = resolve_rel_addr(target.slot_base, rel, self.arena.len(), false)?;
                if k == KIND_SLICE_VIEW {
                    let saddr = slice_view_subslice(&mut self.arena, addr, start, len)?;
                    let r = make_rel_ref(KIND_SLICE_VIEW, saddr, saddr)?;
                    return Some(StrataRef { slot_base: saddr, val: r });
                }
                if k != KIND_VEC && k != KIND_STR && k != KIND_BIN {
                    return None;
                }
                let hdr = self.arena.read_word(addr);
                let total = header_len(hdr);
                if total > 0x0000_FFFF_FFFF_FFFFu64 || start > total || len > total - start {
                    return None;
                }
                let saddr = alloc_slice_view(&mut self.arena, k, addr, total, start, len)?;
                let r = make_rel_ref(KIND_SLICE_VIEW, saddr, saddr)?;
                Some(StrataRef { slot_base: saddr, val: r })
            },
            _ => None,
        }
    }

    // ---- Map (16-way CHAMP HAMT) ----

    pub fn empty_map() -> StrataRef {
        StrataRef { slot_base: 0, val: val_empty_map() }
    }

    pub fn map_get(&self, mref: StrataRef, key: StrataRef) -> (res: Option<StrataRef>)
        requires self.wf(),
    {
        if val_tag(key.val) == ValTag::Ref44 && key.slot_base >= self.arena.len() {
            return None;
        }
        match val_tag(mref.val) {
            ValTag::EmptyMap => None,
            ValTag::Ref44 => {
                if mref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(mref.val);
                if k != KIND_MAP { return None; }
                let addr = resolve_rel_addr(mref.slot_base, rel, self.arena.len(), false)?;
                let kh = val_key_hash(&self.arena, key.slot_base, key.val);
                let (vs, vv) = hamt_get(&self.arena, addr, key.slot_base, key.val, kh)?;
                Some(StrataRef { slot_base: vs, val: vv })
            },
            _ => None,
        }
    }

    pub fn map_set(&mut self, mref: StrataRef, key: StrataRef, val: StrataRef, secure_scrub: bool) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 1024 { return None; }
        if val_tag(key.val) == ValTag::Ref44 && key.slot_base >= self.arena.len() { return None; }
        if val_tag(val.val) == ValTag::Ref44 && val.slot_base >= self.arena.len() { return None; }
        let kh = val_key_hash(&self.arena, key.slot_base, key.val);
        match val_tag(mref.val) {
            ValTag::EmptyMap => {
                let new_addr = hamt_alloc_single(&mut self.arena, 0u8, kh, key.slot_base, key.val, val.slot_base, val.val)?;
                let r = make_rel_ref(KIND_MAP, new_addr, new_addr)?;
                Some(StrataRef { slot_base: new_addr, val: r })
            },
            ValTag::Ref44 => {
                if mref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(mref.val);
                if k != KIND_MAP { return None; }
                let addr = resolve_rel_addr(mref.slot_base, rel, self.arena.len(), false)?;
                let new_addr = hamt_set(&mut self.arena, addr, key.slot_base, key.val, kh, val.slot_base, val.val, 0u8, secure_scrub)?;
                let r = make_rel_ref(KIND_MAP, new_addr, new_addr)?;
                Some(StrataRef { slot_base: new_addr, val: r })
            },
            _ => None,
        }
    }

    pub fn map_delete(&mut self, mref: StrataRef, key: StrataRef, secure_scrub: bool) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 1024 { return None; }
        if val_tag(key.val) == ValTag::Ref44 && key.slot_base >= self.arena.len() { return None; }
        match val_tag(mref.val) {
            ValTag::EmptyMap => Some(Self::empty_map()),
            ValTag::Ref44 => {
                if mref.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(mref.val);
                if k != KIND_MAP { return None; }
                let addr = resolve_rel_addr(mref.slot_base, rel, self.arena.len(), false)?;
                let kh = val_key_hash(&self.arena, key.slot_base, key.val);
                match hamt_delete(&mut self.arena, addr, key.slot_base, key.val, kh, 0u8, secure_scrub).ok()? {
                    Some(new_addr) => {
                        let r = make_rel_ref(KIND_MAP, new_addr, new_addr)?;
                        Some(StrataRef { slot_base: new_addr, val: r })
                    },
                    None => Some(Self::empty_map()),
                }
            },
            _ => None,
        }
    }

    // ---- Record + Shape (O(1) Struct-Comparable Updates) ----

    pub fn record_new(&mut self, fields: &[(&[u8], StrataRef)]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let n = fields.len();
        if n > 65535usize { return None; }
        let mut sids_vals: Vec<(u32, StrataRef)> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                i <= n && n == fields@.len(),
                sids_vals@.len() == i,
            decreases n - i,
        {
            let sid = self.syms.intern(fields[i].0)?;
            let fval = fields[i].1;
            if val_tag(fval.val) == ValTag::Ref44 && fval.slot_base >= self.arena.len() {
                return None;
            }
            sids_vals.push((sid, fval));
            i = i + 1;
        }
        // Insertion sort by symbol ID for canonical Shape!
        let mut a: usize = 1;
        while a < n
            invariant
                self.wf(),
                n == sids_vals@.len(),
                1 <= a || n == 0,
                a <= n || n == 0,
            decreases n - a,
        {
            let mut b = a;
            while b > 0
                invariant
                    self.wf(),
                    n == sids_vals@.len(),
                    b <= a && a < n,
                decreases b,
            {
                if sids_vals[b - 1].0 > sids_vals[b].0 {
                    let prev = sids_vals[b - 1];
                    let curr = sids_vals[b];
                    sids_vals.set(b - 1, curr);
                    sids_vals.set(b, prev);
                    b = b - 1;
                } else {
                    break;
                }
            }
            a = a + 1;
        }
        let mut sids: Vec<u32> = Vec::with_capacity(n);
        let mut j: usize = 0;
        while j < n
            invariant
                self.wf(),
                j <= n && n == sids_vals@.len(),
                sids@.len() == j,
                forall |x: int, y: int| 0 <= x < y < j ==> sids@[x] < sids@[y],
            decreases n - j,
        {
            let sid = sids_vals[j].0;
            if j > 0 && sid <= sids[j - 1] { return None; }
            sids.push(sid);
            j = j + 1;
        }
        if self.arena.len() > usize::MAX - 8 - 2 * n { return None; }
        let shape_addr = get_or_alloc_shape(&mut self.arena, &mut self.shapes, sids.as_slice());
        if self.arena.len() > usize::MAX - 2 - n { return None; }
        let rec_addr = self.arena.alloc_words(2 + n);
        let alen = self.arena.len();
        let sref = make_rel_ref(KIND_SHAPE, rec_addr + 1, shape_addr)?;
        self.arena.write_word_mutable(rec_addr, pack_header(KIND_RECORD, 0u8, n as u64));
        self.arena.write_word_mutable(rec_addr + 1, sref.raw);
        let mut k: usize = 0;
        while k < n
            invariant
                self.wf(),
                self.arena.freeze_watermark <= rec_addr,
                alen == self.arena.words@.len(),
                rec_addr + 2 + n <= alen,
                n == sids_vals@.len(),
                k <= n,
            decreases n - k,
        {
            let fval = sids_vals[k].1;
            let rv = match val_tag(fval.val) {
                ValTag::Ref44 => {
                    if fval.slot_base >= alen { return None; }
                    rebase_val64(fval.val, fval.slot_base, rec_addr + 2 + k, alen, false)?
                },
                _ => fval.val,
            };
            self.arena.write_word_mutable(rec_addr + 2 + k, rv.raw);
            k = k + 1;
        }
        let r = make_rel_ref(KIND_RECORD, rec_addr, rec_addr)?;
        Some(StrataRef { slot_base: rec_addr, val: r })
    }

    pub fn record_get(&self, rref: StrataRef, field_name: &[u8]) -> (res: Option<StrataRef>)
        requires self.wf(),
    {
        if rref.slot_base >= self.arena.len() { return None; }
        let (k, rel) = match val_tag(rref.val) {
            ValTag::Ref44 => decode_ref44(rref.val),
            _ => return None,
        };
        if k != KIND_RECORD { return None; }
        let rec_addr = resolve_rel_addr(rref.slot_base, rel, self.arena.len(), false)?;
        let sid = self.syms.lookup(field_name)?;
        if self.arena.len() - rec_addr < 2 { return None; }
        let rhdr = self.arena.read_word(rec_addr);
        if header_kind(rhdr) != KIND_RECORD { return None; }
        let fcnt_u64 = header_len(rhdr);
        if fcnt_u64 > 65535u64 { return None; }
        let fcnt = fcnt_u64 as usize;
        if self.arena.len() - rec_addr < 2 + fcnt { return None; }
        let sref = Val64 { raw: self.arena.read_word(rec_addr + 1) };
        let (sk, srel) = match val_tag(sref) {
            ValTag::Ref44 => decode_ref44(sref),
            _ => return None,
        };
        if sk != KIND_SHAPE { return None; }
        let shape_addr = resolve_rel_addr(rec_addr + 1, srel, self.arena.len(), false)?;
        if self.arena.len() - shape_addr < 2 + fcnt { return None; }
        let shdr = self.arena.read_word(shape_addr);
        if header_kind(shdr) != KIND_SHAPE || header_len(shdr) != fcnt_u64 { return None; }
        if !shape_is_strictly_sorted(&self.arena, shape_addr, fcnt) { return None; }
        let slot = shape_find_slot(&self.arena, shape_addr, fcnt, sid)?;
        let v = Val64 { raw: self.arena.read_word(rec_addr + 2 + slot) };
        Some(StrataRef { slot_base: rec_addr + 2 + slot, val: v })
    }

    pub fn record_set(&mut self, rref: StrataRef, field_name: &[u8], val: StrataRef) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 70000 { return None; }
        if rref.slot_base >= self.arena.len() { return None; }
        let (k, rel) = match val_tag(rref.val) {
            ValTag::Ref44 => decode_ref44(rref.val),
            _ => return None,
        };
        if k != KIND_RECORD { return None; }
        let rec_addr = resolve_rel_addr(rref.slot_base, rel, self.arena.len(), false)?;
        let sid = self.syms.lookup(field_name)?;
        if self.arena.len() - rec_addr < 2 { return None; }
        let rhdr = self.arena.read_word(rec_addr);
        if header_kind(rhdr) != KIND_RECORD { return None; }
        let fcnt_u64 = header_len(rhdr);
        if fcnt_u64 > 65535u64 { return None; }
        let fcnt = fcnt_u64 as usize;
        if self.arena.len() - rec_addr < 2 + fcnt { return None; }
        if rec_addr < self.arena.freeze_watermark && self.arena.freeze_watermark - rec_addr < 2 + fcnt {
            return None;
        }
        let sref = Val64 { raw: self.arena.read_word(rec_addr + 1) };
        let (sk, srel) = match val_tag(sref) {
            ValTag::Ref44 => decode_ref44(sref),
            _ => return None,
        };
        if sk != KIND_SHAPE { return None; }
        let shape_addr = resolve_rel_addr(rec_addr + 1, srel, self.arena.len(), false)?;
        if self.arena.len() - shape_addr < 2 + fcnt { return None; }
        let shdr = self.arena.read_word(shape_addr);
        if header_kind(shdr) != KIND_SHAPE || header_len(shdr) != fcnt_u64 { return None; }
        if !shape_is_strictly_sorted(&self.arena, shape_addr, fcnt) { return None; }
        let slot = shape_find_slot(&self.arena, shape_addr, fcnt, sid)?;
        let new_rec_addr = record_set_slot(&mut self.arena, rec_addr, slot, val_nil())?;
        let alen = self.arena.len();
        if alen - new_rec_addr <= 2 + slot { return None; }
        let rv = match val_tag(val.val) {
            ValTag::Ref44 => {
                if val.slot_base >= alen { return None; }
                rebase_val64(val.val, val.slot_base, new_rec_addr + 2 + slot, alen, false)?
            },
            _ => val.val,
        };
        self.arena.write_word_mutable(new_rec_addr + 2 + slot, rv.raw);
        let r = make_rel_ref(KIND_RECORD, new_rec_addr, new_rec_addr)?;
        Some(StrataRef { slot_base: new_rec_addr, val: r })
    }

    // ---- Set, Variant, OrderedMap ----

    pub fn set_new(&mut self, elems: &[StrataRef]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let n = elems.len();
        if n > 65535usize { return None; }
        if self.arena.len() > usize::MAX - 1 - n { return None; }
        let addr = self.arena.alloc_words(1 + n);
        let alen = self.arena.len();
        self.arena.write_word_mutable(addr, pack_header(KIND_SET, 0u8, n as u64));
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                self.arena.freeze_watermark <= addr,
                alen == self.arena.words@.len(),
                addr + 1 + n <= alen,
                n == elems@.len(),
                i <= n,
            decreases n - i,
        {
            let e = elems[i];
            let rv = match val_tag(e.val) {
                ValTag::Ref44 => {
                    if e.slot_base >= alen { return None; }
                    rebase_val64(e.val, e.slot_base, addr + 1 + i, alen, false)?
                },
                _ => e.val,
            };
            self.arena.write_word_mutable(addr + 1 + i, rv.raw);
            i = i + 1;
        }
        let r = make_rel_ref(KIND_SET, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn variant_new(&mut self, tag_name: &[u8], payload: StrataRef) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.arena.len() > usize::MAX - 2 { return None; }
        let sid = self.syms.intern(tag_name)?;
        let addr = self.arena.alloc_words(2);
        let alen = self.arena.len();
        assert(addr + 2 <= alen && alen <= usize::MAX);
        let rv = match val_tag(payload.val) {
            ValTag::Ref44 => {
                if payload.slot_base >= alen { return None; }
                rebase_val64(payload.val, payload.slot_base, addr + 1, alen, false)?
            },
            _ => payload.val,
        };
        self.arena.write_word_mutable(addr, pack_header(KIND_VARIANT, 0u8, sid as u64));
        self.arena.write_word_mutable(addr + 1, rv.raw);
        let r = make_rel_ref(KIND_VARIANT, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    pub fn ordered_map_new(&mut self, pairs: &[(StrataRef, StrataRef)]) -> (res: Option<StrataRef>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let n = pairs.len();
        if n > 65535usize { return None; }
        if self.arena.len() > usize::MAX - 1 - 2 * n { return None; }
        let addr = self.arena.alloc_words(1 + 2 * n);
        let alen = self.arena.len();
        self.arena.write_word_mutable(addr, pack_header(KIND_ORDERED_MAP, 0u8, n as u64));
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                self.arena.freeze_watermark <= addr,
                alen == self.arena.words@.len(),
                addr + 1 + 2 * n <= alen,
                n == pairs@.len(),
                i <= n,
            decreases n - i,
        {
            let (k, v) = pairs[i];
            let rk = match val_tag(k.val) {
                ValTag::Ref44 => {
                    if k.slot_base >= alen { return None; }
                    rebase_val64(k.val, k.slot_base, addr + 1 + 2 * i, alen, false)?
                },
                _ => k.val,
            };
            let rv = match val_tag(v.val) {
                ValTag::Ref44 => {
                    if v.slot_base >= alen { return None; }
                    rebase_val64(v.val, v.slot_base, addr + 1 + 2 * i + 1, alen, false)?
                },
                _ => v.val,
            };
            self.arena.write_word_mutable(addr + 1 + 2 * i, rk.raw);
            self.arena.write_word_mutable(addr + 1 + 2 * i + 1, rv.raw);
            i = i + 1;
        }
        let r = make_rel_ref(KIND_ORDERED_MAP, addr, addr)?;
        Some(StrataRef { slot_base: addr, val: r })
    }

    // ---- Readback helpers ----

    pub fn read_bytes(&self, r: StrataRef) -> (res: Option<Vec<u8>>)
        requires self.wf(),
    {
        match val_tag(r.val) {
            ValTag::Ref44 => {
                if r.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(r.val);
                if k == KIND_SLICE_VIEW {
                    let addr = resolve_rel_addr(r.slot_base, rel, self.arena.len(), false)?;
                    let (sk, backing_addr, start, slice_len) = slice_view_read_meta(&self.arena, addr)?;
                    if sk != KIND_STR && sk != KIND_BIN { return None; }
                    let bhdr = self.arena.read_word(backing_addr);
                    if header_kind(bhdr) != sk { return None; }
                    let blen_u64 = header_len(bhdr);
                    if blen_u64 > 16777216u64 || start > blen_u64 || slice_len > blen_u64 - start {
                        return None;
                    }
                    let wc = words_for_bytes(blen_u64 as usize);
                    if self.arena.len() - backing_addr < 1 + wc { return None; }
                    let all_bytes = read_bytes_from_arena(&self.arena, backing_addr + 1, blen_u64 as usize);
                    let all_len = all_bytes.len();
                    let s = start as usize;
                    let l = slice_len as usize;
                    let mut out: Vec<u8> = Vec::with_capacity(l);
                    let mut i: usize = 0;
                    while i < l
                        invariant
                            i <= l,
                            all_len == all_bytes@.len(),
                            s + l <= all_len,
                        decreases l - i,
                    {
                        out.push(all_bytes[s + i]);
                        i = i + 1;
                    }
                    return Some(out);
                }
                read_str_or_bin_bytes(&self.arena, r.slot_base, r.val)
            },
            _ => read_str_or_bin_bytes(&self.arena, r.slot_base, r.val),
        }
    }

    pub fn read_i64(&self, r: StrataRef) -> (res: Option<i64>)
        requires self.wf(),
    {
        match val_tag(r.val) {
            ValTag::I48 => Some(decode_i48(r.val)),
            ValTag::Ref44 => {
                if r.slot_base >= self.arena.len() { return None; }
                let (k, rel) = decode_ref44(r.val);
                if k != KIND_I64 { return None; }
                let addr = resolve_rel_addr(r.slot_base, rel, self.arena.len(), false)?;
                if self.arena.len() - addr < 2 { return None; }
                #[cfg_attr(verus_keep_ghost, verifier::truncate)]
                let v = self.arena.read_word(addr + 1) as i64;
                Some(v)
            },
            _ => None,
        }
    }

    // ---- Merkle Hashing, Vacuum & Wire Serialization ----

    pub fn merkle_hash(&mut self, r: StrataRef) -> (res: Option<Digest32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        merkle_hash_val(&self.arena, &self.syms, r.slot_base, r.val, &mut self.merkle_cache, 0)
    }

    pub fn vacuum(&mut self, root: StrataRef, secure_scrub_old: bool) -> (res: Option<(StrataStore, StrataRef)>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            secure_scrub_old ==> forall |i: int| 0 <= i < final(self).arena.words@.len() ==> final(self).arena.words@[i] == 0u64,
            match res {
                Some((st, _)) => st.wf(),
                None => true,
            },
    {
        let (a, s, sh, slot, val) = vacuum_arena(&mut self.arena, &self.syms, root.slot_base, root.val, secure_scrub_old)?;
        Some((
            StrataStore { arena: a, syms: s, shapes: sh, merkle_cache: MerkleCache::new() },
            StrataRef { slot_base: slot, val },
        ))
    }

    pub fn export_wire(&self, root: StrataRef) -> (res: Option<Vec<u8>>)
        requires self.wf(),
    {
        export_wire(&self.arena, &self.syms, root.slot_base, root.val)
    }

    pub fn export_wire_with_mode(&self, root: StrataRef, mode: WireIntegrityMode) -> (res: Option<Vec<u8>>)
        requires self.wf(),
    {
        export_wire_with_mode(&self.arena, &self.syms, root.slot_base, root.val, mode)
    }

    pub fn export_wire_mac_only(&self, root: StrataRef) -> (res: Option<Vec<u8>>)
        requires self.wf(),
    {
        export_wire_mac_only(&self.arena, &self.syms, root.slot_base, root.val)
    }

    pub fn export_wire_no_hash(&self, root: StrataRef) -> (res: Option<Vec<u8>>)
        requires self.wf(),
    {
        export_wire_no_hash(&self.arena, &self.syms, root.slot_base, root.val)
    }

    pub fn import_wire(bytes: &[u8], budget: WireBudget) -> Result<(StrataStore, StrataRef, Digest32, WireStats), WireError> {
        let (arena, syms, slot, val, merkle, stats) = decode_wire_checked(bytes, budget)?;
        Ok((
            StrataStore { arena, syms, shapes: ShapeCache::new(), merkle_cache: MerkleCache::new() },
            StrataRef { slot_base: slot, val },
            merkle,
            stats,
        ))
    }

    pub fn import_wire_with_mode(bytes: &[u8], budget: WireBudget, mode: WireIntegrityMode) -> Result<(StrataStore, StrataRef, Digest32, WireStats), WireError> {
        let (arena, syms, slot, val, merkle, stats) = decode_wire_with_mode(bytes, budget, mode)?;
        Ok((
            StrataStore { arena, syms, shapes: ShapeCache::new(), merkle_cache: MerkleCache::new() },
            StrataRef { slot_base: slot, val },
            merkle,
            stats,
        ))
    }

    pub fn import_wire_mac_only(bytes: &[u8], budget: WireBudget) -> Result<(StrataStore, StrataRef, Digest32, WireStats), WireError> {
        let (arena, syms, slot, val, merkle, stats) = decode_wire_mac_only(bytes, budget)?;
        Ok((
            StrataStore { arena, syms, shapes: ShapeCache::new(), merkle_cache: MerkleCache::new() },
            StrataRef { slot_base: slot, val },
            merkle,
            stats,
        ))
    }

    pub fn import_wire_no_hash(bytes: &[u8], budget: WireBudget) -> Result<(StrataStore, StrataRef, Digest32, WireStats), WireError> {
        let (arena, syms, slot, val, merkle, stats) = decode_wire_no_hash(bytes, budget)?;
        Ok((
            StrataStore { arena, syms, shapes: ShapeCache::new(), merkle_cache: MerkleCache::new() },
            StrataRef { slot_base: slot, val },
            merkle,
            stats,
        ))
    }
}

} // verus!
