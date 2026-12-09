use vstd::prelude::*;

verus! {

pub const PERM_READ: u32 = 1u32;
pub const PERM_WRITE: u32 = 2u32;
pub const PERM_EXEC: u32 = 4u32;
pub const PERM_GRANT: u32 = 8u32;
pub const PERM_SCRUB: u32 = 16u32;
pub const PERM_ALL: u32 = 31u32;

pub const MAX_REGION_WORDS: usize = 65_536;
pub const MAX_FOT_ENTRIES: usize = 4_096;
pub const MAX_REGIONS: usize = 65_536;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CapError {
    PermissionDenied,
    OutOfBounds,
    UseAfterScrub,
    InvalidObject,
    CapacityExceeded,
    Overflow,
    PartialScrubDenied,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CapPtr {
    pub obj_id: u32,
    pub offset: u32,
    pub span: u32,
    pub perms: u32,
    pub generation: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FOTEntry {
    pub target_obj: u32,
    pub offset: u32,
    pub span: u32,
    pub perms: u32,
    pub generation: u32,
}

pub struct Region {
    pub words: Vec<u64>,
    pub generation: u32,
    pub scrubbed: bool,
    pub fot: Vec<FOTEntry>,
}

pub struct CapHeap {
    pub regions: Vec<Region>,
}

pub open spec fn spec_perm_subset(sub: u32, sup: u32) -> bool {
    (sub & sup) == sub
}

pub open spec fn spec_cap_live(heap: &CapHeap, cap: CapPtr) -> bool {
    (cap.obj_id as int) < heap.regions@.len()
        && !heap.regions@[cap.obj_id as int].scrubbed
        && heap.regions@[cap.obj_id as int].generation == cap.generation
        && (cap.offset as int) + (cap.span as int) <= heap.regions@[cap.obj_id as int].words@.len()
}

pub open spec fn spec_heap_wf(heap: &CapHeap) -> bool {
    forall |i: int| 0 <= i && i < heap.regions@.len() ==>
        (#[trigger] heap.regions@[i]).words@.len() <= MAX_REGION_WORDS as int
        && heap.regions@[i].generation >= 1u32
        && (heap.regions@[i].scrubbed ==>
            forall |k: int| 0 <= k && k < heap.regions@[i].words@.len() ==>
                heap.regions@[i].words@[k] == 0u64)
}

pub fn perm_subset(sub: u32, sup: u32) -> (res: bool)
    ensures
        res == spec_perm_subset(sub, sup),
{
    (sub & sup) == sub
}

/// Monotonically attenuates `cap` to a sub-slice `[offset + sub_offset, offset + sub_offset + sub_span)`
/// and a permission subset `req_perms`. Cannot escalate permissions or widen bounds.
pub fn attenuate(
    cap: CapPtr,
    sub_offset: u32,
    sub_span: u32,
    req_perms: u32,
) -> (res: Result<CapPtr, CapError>)
    ensures
        match res {
            Ok(out) => {
                out.obj_id == cap.obj_id
                    && out.generation == cap.generation
                    && spec_perm_subset(req_perms, cap.perms)
                    && out.perms == req_perms
                    && (out.offset as int) == (cap.offset as int) + (sub_offset as int)
                    && out.span == sub_span
                    && (sub_offset as int) + (sub_span as int) <= (cap.span as int)
            }
            Err(_) => {
                !spec_perm_subset(req_perms, cap.perms)
                    || (sub_offset as int) + (sub_span as int) > (cap.span as int)
                    || (cap.offset as int) + (sub_offset as int) > u32::MAX as int
            }
        },
{
    if !perm_subset(req_perms, cap.perms) {
        return Err(CapError::PermissionDenied);
    }
    let end_sub = match sub_offset.checked_add(sub_span) {
        Some(v) => v,
        None => return Err(CapError::OutOfBounds),
    };
    if end_sub > cap.span {
        return Err(CapError::OutOfBounds);
    }
    let new_off = match cap.offset.checked_add(sub_offset) {
        Some(v) => v,
        None => return Err(CapError::Overflow),
    };
    Ok(CapPtr {
        obj_id: cap.obj_id,
        offset: new_off,
        span: sub_span,
        perms: req_perms,
        generation: cap.generation,
    })
}

impl CapHeap {
    pub fn new() -> (res: Self)
        ensures
            spec_heap_wf(&res),
            res.regions@.len() == 0,
    {
        CapHeap { regions: Vec::new() }
    }

    pub fn alloc_region(&mut self, len: usize, init_val: u64) -> (res: Result<CapPtr, CapError>)
        requires
            spec_heap_wf(old(self)),
        ensures
            spec_heap_wf(final(self)),
            match res {
                Ok(cap) => {
                    spec_cap_live(final(self), cap)
                        && (cap.obj_id as int) == old(self).regions@.len()
                        && cap.offset == 0u32
                        && (cap.span as int) == len as int
                        && cap.perms == PERM_ALL
                        && cap.generation == 1u32
                        && final(self).regions@.len() == old(self).regions@.len() + 1
                        && (forall |k: int| 0 <= k && k < len as int ==>
                            final(self).regions@[cap.obj_id as int].words@[k] == init_val)
                        && (forall |j: int| 0 <= j && j < old(self).regions@.len() ==>
                            final(self).regions@[j] == old(self).regions@[j])
                }
                Err(_) => final(self).regions@ == old(self).regions@,
            },
    {
        if len > MAX_REGION_WORDS || self.regions.len() >= MAX_REGIONS {
            return Err(CapError::CapacityExceeded);
        }
        let mut words: Vec<u64> = Vec::with_capacity(len);
        let mut i: usize = 0;
        while i < len
            invariant
                0 <= i <= len,
                len <= MAX_REGION_WORDS,
                words@.len() == i as int,
                forall |k: int| 0 <= k && k < i as int ==> words@[k] == init_val,
            decreases len - i,
        {
            words.push(init_val);
            i += 1;
        }
        let obj_id = self.regions.len() as u32;
        self.regions.push(Region {
            words,
            generation: 1u32,
            scrubbed: false,
            fot: Vec::new(),
        });
        Ok(CapPtr {
            obj_id,
            offset: 0u32,
            span: len as u32,
            perms: PERM_ALL,
            generation: 1u32,
        })
    }

    pub fn cap_load(&self, cap: CapPtr, idx: u32) -> (res: Result<u64, CapError>)
        requires
            spec_heap_wf(self),
        ensures
            match res {
                Ok(v) => {
                    spec_cap_live(self, cap)
                        && (cap.perms & PERM_READ) != 0u32
                        && idx < cap.span
                        && (cap.offset as int) + (idx as int) < self.regions@[cap.obj_id as int].words@.len()
                        && v == self.regions@[cap.obj_id as int].words@[(cap.offset as int) + (idx as int)]
                }
                Err(_) => true,
            },
    {
        if (cap.perms & PERM_READ) == 0u32 {
            return Err(CapError::PermissionDenied);
        }
        if (cap.obj_id as usize) >= self.regions.len() {
            return Err(CapError::InvalidObject);
        }
        let reg = &self.regions[cap.obj_id as usize];
        if reg.scrubbed || reg.generation != cap.generation {
            return Err(CapError::UseAfterScrub);
        }
        if idx >= cap.span {
            return Err(CapError::OutOfBounds);
        }
        if (cap.offset as usize) > reg.words.len() || (cap.span as usize) > reg.words.len() - (cap.offset as usize) {
            return Err(CapError::OutOfBounds);
        }
        let eff_idx = (cap.offset as usize) + (idx as usize);
        Ok(reg.words[eff_idx])
    }

    pub fn cap_store(&mut self, cap: CapPtr, idx: u32, val: u64) -> (res: Result<(), CapError>)
        requires
            spec_heap_wf(old(self)),
        ensures
            spec_heap_wf(final(self)),
            final(self).regions@.len() == old(self).regions@.len(),
            match res {
                Ok(()) => {
                    spec_cap_live(old(self), cap)
                        && spec_cap_live(final(self), cap)
                        && (cap.perms & PERM_WRITE) != 0u32
                        && idx < cap.span
                        && final(self).regions@[cap.obj_id as int].words@.len() == old(self).regions@[cap.obj_id as int].words@.len()
                        && final(self).regions@[cap.obj_id as int].words@[(cap.offset as int) + (idx as int)] == val
                        && (forall |k: int| 0 <= k && k < final(self).regions@[cap.obj_id as int].words@.len()
                            && k != (cap.offset as int) + (idx as int) ==>
                            final(self).regions@[cap.obj_id as int].words@[k] == old(self).regions@[cap.obj_id as int].words@[k])
                        && (forall |j: int| 0 <= j && j < final(self).regions@.len() && j != cap.obj_id as int ==>
                            final(self).regions@[j] == old(self).regions@[j])
                }
                Err(_) => final(self).regions@ == old(self).regions@,
            },
    {
        if (cap.perms & PERM_WRITE) == 0u32 {
            return Err(CapError::PermissionDenied);
        }
        if (cap.obj_id as usize) >= self.regions.len() {
            return Err(CapError::InvalidObject);
        }
        if self.regions[cap.obj_id as usize].scrubbed
            || self.regions[cap.obj_id as usize].generation != cap.generation
        {
            return Err(CapError::UseAfterScrub);
        }
        if idx >= cap.span {
            return Err(CapError::OutOfBounds);
        }
        let wlen = self.regions[cap.obj_id as usize].words.len();
        if (cap.offset as usize) > wlen || (cap.span as usize) > wlen - (cap.offset as usize) {
            return Err(CapError::OutOfBounds);
        }
        let eff_idx = (cap.offset as usize) + (idx as usize);
        let mut reg = Region {
            words: Vec::new(),
            generation: 1u32,
            scrubbed: false,
            fot: Vec::new(),
        };
        std::mem::swap(&mut reg, &mut self.regions[cap.obj_id as usize]);
        reg.words.set(eff_idx, val);
        std::mem::swap(&mut reg, &mut self.regions[cap.obj_id as usize]);
        Ok(())
    }

    /// Installs a cross-object Twizzler Foreign Object Table (FOT) capability entry in `src_cap`'s region.
    pub fn add_fot_edge(&mut self, src_cap: CapPtr, target_cap: CapPtr) -> (res: Result<u32, CapError>)
        requires
            spec_heap_wf(old(self)),
        ensures
            spec_heap_wf(final(self)),
            final(self).regions@.len() == old(self).regions@.len(),
            match res {
                Ok(slot) => {
                    spec_cap_live(old(self), src_cap)
                        && spec_cap_live(old(self), target_cap)
                        && (src_cap.perms & PERM_WRITE) != 0u32
                        && (target_cap.perms & PERM_GRANT) != 0u32
                        && (slot as int) < final(self).regions@[src_cap.obj_id as int].fot@.len()
                }
                Err(_) => final(self).regions@ == old(self).regions@,
            },
    {
        if (src_cap.perms & PERM_WRITE) == 0u32 || (target_cap.perms & PERM_GRANT) == 0u32 {
            return Err(CapError::PermissionDenied);
        }
        if (src_cap.obj_id as usize) >= self.regions.len()
            || (target_cap.obj_id as usize) >= self.regions.len()
        {
            return Err(CapError::InvalidObject);
        }
        {
            let sreg = &self.regions[src_cap.obj_id as usize];
            if sreg.scrubbed || sreg.generation != src_cap.generation {
                return Err(CapError::UseAfterScrub);
            }
            if (src_cap.offset as usize) > sreg.words.len()
                || (src_cap.span as usize) > sreg.words.len() - (src_cap.offset as usize)
            {
                return Err(CapError::OutOfBounds);
            }
            if sreg.fot.len() >= MAX_FOT_ENTRIES {
                return Err(CapError::CapacityExceeded);
            }
        }
        {
            let treg = &self.regions[target_cap.obj_id as usize];
            if treg.scrubbed || treg.generation != target_cap.generation {
                return Err(CapError::UseAfterScrub);
            }
            if (target_cap.offset as usize) > treg.words.len()
                || (target_cap.span as usize) > treg.words.len() - (target_cap.offset as usize)
            {
                return Err(CapError::OutOfBounds);
            }
        }
        let slot = self.regions[src_cap.obj_id as usize].fot.len() as u32;
        let entry = FOTEntry {
            target_obj: target_cap.obj_id,
            offset: target_cap.offset,
            span: target_cap.span,
            perms: target_cap.perms,
            generation: target_cap.generation,
        };
        let mut reg = Region {
            words: Vec::new(),
            generation: 1u32,
            scrubbed: false,
            fot: Vec::new(),
        };
        std::mem::swap(&mut reg, &mut self.regions[src_cap.obj_id as usize]);
        reg.fot.push(entry);
        std::mem::swap(&mut reg, &mut self.regions[src_cap.obj_id as usize]);
        Ok(slot)
    }

    /// Dereferences a Foreign Object Table slot from `src_cap`'s object with monotonic attenuation.
    pub fn deref_fot(&self, src_cap: CapPtr, fot_slot: u32, req_perms: u32) -> (res: Result<CapPtr, CapError>)
        requires
            spec_heap_wf(self),
        ensures
            match res {
                Ok(out) => {
                    spec_cap_live(self, src_cap)
                        && spec_cap_live(self, out)
                        && (src_cap.perms & PERM_READ) != 0u32
                        && out.perms == req_perms
                }
                Err(_) => true,
            },
    {
        if (src_cap.perms & PERM_READ) == 0u32 {
            return Err(CapError::PermissionDenied);
        }
        if (src_cap.obj_id as usize) >= self.regions.len() {
            return Err(CapError::InvalidObject);
        }
        let sreg = &self.regions[src_cap.obj_id as usize];
        if sreg.scrubbed || sreg.generation != src_cap.generation {
            return Err(CapError::UseAfterScrub);
        }
        if (src_cap.offset as usize) > sreg.words.len()
            || (src_cap.span as usize) > sreg.words.len() - (src_cap.offset as usize)
        {
            return Err(CapError::OutOfBounds);
        }
        if (fot_slot as usize) >= sreg.fot.len() {
            return Err(CapError::OutOfBounds);
        }
        let entry = sreg.fot[fot_slot as usize];
        if !perm_subset(req_perms, entry.perms) {
            return Err(CapError::PermissionDenied);
        }
        if (entry.target_obj as usize) >= self.regions.len() {
            return Err(CapError::InvalidObject);
        }
        let treg = &self.regions[entry.target_obj as usize];
        if treg.scrubbed || treg.generation != entry.generation {
            return Err(CapError::UseAfterScrub);
        }
        if (entry.offset as usize) > treg.words.len()
            || (entry.span as usize) > treg.words.len() - (entry.offset as usize)
        {
            return Err(CapError::OutOfBounds);
        }
        Ok(CapPtr {
            obj_id: entry.target_obj,
            offset: entry.offset,
            span: entry.span,
            perms: req_perms,
            generation: entry.generation,
        })
    }

    /// Consumes a full-region `PERM_SCRUB` capability, zeroes every word of the region,
    /// clears its Foreign Object Table, and bumps `generation` so all stale aliases fail.
    pub fn secure_scrub_region(&mut self, cap: CapPtr) -> (res: Result<(), CapError>)
        requires
            spec_heap_wf(old(self)),
        ensures
            spec_heap_wf(final(self)),
            final(self).regions@.len() == old(self).regions@.len(),
            match res {
                Ok(()) => {
                    spec_cap_live(old(self), cap)
                        && (cap.perms & PERM_SCRUB) != 0u32
                        && final(self).regions@[cap.obj_id as int].scrubbed
                        && final(self).regions@[cap.obj_id as int].generation != cap.generation
                        && (forall |k: int| 0 <= k && k < final(self).regions@[cap.obj_id as int].words@.len() ==>
                            final(self).regions@[cap.obj_id as int].words@[k] == 0u64)
                        && (forall |j: int| 0 <= j && j < final(self).regions@.len() && j != cap.obj_id as int ==>
                            final(self).regions@[j] == old(self).regions@[j])
                }
                Err(_) => final(self).regions@ == old(self).regions@,
            },
    {
        if (cap.perms & PERM_SCRUB) == 0u32 {
            return Err(CapError::PermissionDenied);
        }
        if (cap.obj_id as usize) >= self.regions.len() {
            return Err(CapError::InvalidObject);
        }
        let wlen = self.regions[cap.obj_id as usize].words.len();
        if self.regions[cap.obj_id as usize].scrubbed
            || self.regions[cap.obj_id as usize].generation != cap.generation
        {
            return Err(CapError::UseAfterScrub);
        }
        if cap.offset != 0u32 || (cap.span as usize) != wlen {
            return Err(CapError::PartialScrubDenied);
        }
        let next_gen = match cap.generation.checked_add(1u32) {
            Some(g) => g,
            None => return Err(CapError::Overflow),
        };
        let mut reg = Region {
            words: Vec::new(),
            generation: 1u32,
            scrubbed: false,
            fot: Vec::new(),
        };
        std::mem::swap(&mut reg, &mut self.regions[cap.obj_id as usize]);
        let mut i: usize = 0;
        while i < reg.words.len()
            invariant
                0 <= i <= reg.words@.len(),
                reg.words@.len() == wlen,
                forall |k: int| 0 <= k && k < i as int ==> reg.words@[k] == 0u64,
            decreases reg.words@.len() - i,
        {
            reg.words.set(i, 0u64);
            i += 1;
        }
        reg.fot.clear();
        reg.scrubbed = true;
        reg.generation = next_gen;
        std::mem::swap(&mut reg, &mut self.regions[cap.obj_id as usize]);
        Ok(())
    }
}

} // verus!
