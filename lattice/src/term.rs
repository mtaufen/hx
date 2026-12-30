use vstd::prelude::*;

verus! {

pub type TermId = u32;

pub const MAX_TERM_DEPTH: usize = 128;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum TermNode {
    ConstI64 { val: i64 },
    ConstSym { sym: u32 },
    BVar { idx: u32 },
    Meta { id: u32 },
    /// Content-addressed BLAKE3 hash reference into `TermPool::hashes[hash_idx]`.
    Ref { hash_idx: u32 },
    /// Intra-SCC mutual-recursion reference `(scc_hash, member_idx)` (Unison-style).
    CycleRef { member_idx: u32 },
    Op {
        dialect: u32,
        op: u32,
        bind_mask: u32,
        args_start: u32,
        args_len: u32,
    },
}

#[derive(Clone, Debug)]
pub struct TermPool {
    pub nodes: Vec<TermNode>,
    pub args: Vec<u32>,
    pub hashes: Vec<[u8; 32]>,
}

/// Verified byte-for-byte equality on 32-byte BLAKE3 digests.
pub fn hashes_eq(a: &[u8; 32], b: &[u8; 32]) -> (res: bool)
    ensures
        res == (a@ == b@),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall |j: int| 0 <= j < (i as int) ==> a@[j] == b@[j],
        decreases 32 - i,
    {
        if a[i] != b[i] {
            assert(a@[i as int] != b@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub open spec fn spec_node_wf(
    nodes: Seq<TermNode>,
    args: Seq<u32>,
    hashes: Seq<[u8; 32]>,
    idx: int,
) -> bool {
    match nodes[idx] {
        TermNode::Ref { hash_idx } => (hash_idx as int) < hashes.len(),
        TermNode::Op { args_start, args_len, .. } => {
            (args_start as int) + (args_len as int) <= args.len()
                && (forall |k: int|
                    (args_start as int) <= k && k < (args_start as int) + (args_len as int)
                    ==> (#[trigger] args[k] as int) < idx)
        }
        _ => true,
    }
}

pub open spec fn spec_pool_wf(pool: &TermPool) -> bool {
    pool.nodes@.len() <= u32::MAX as int
        && pool.args@.len() <= u32::MAX as int
        && pool.hashes@.len() <= u32::MAX as int
        && (forall |i: int| 0 <= i && i < pool.nodes@.len()
            ==> #[trigger] spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, i))
}

pub fn check_pool_wf(pool: &TermPool) -> (res: bool)
    ensures
        res == spec_pool_wf(pool),
{
    if pool.nodes.len() > (u32::MAX as usize)
        || pool.args.len() > (u32::MAX as usize)
        || pool.hashes.len() > (u32::MAX as usize)
    {
        return false;
    }
    let n = pool.nodes.len();
    let m = pool.args.len();
    let h = pool.hashes.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == pool.nodes@.len(),
            m == pool.args@.len(),
            h == pool.hashes@.len(),
            forall |j: int| 0 <= j && j < (i as int)
                ==> #[trigger] spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, j),
        decreases n - i,
    {
        match pool.nodes[i] {
            TermNode::Ref { hash_idx } => {
                if (hash_idx as usize) >= h {
                    assert(!spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, i as int));
                    return false;
                }
            }
            TermNode::Op { args_start, args_len, .. } => {
                let s = args_start as usize;
                let l = args_len as usize;
                if s > m || l > m - s {
                    assert(!spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, i as int));
                    return false;
                }
                let end = s + l;
                let mut k: usize = s;
                while k < end
                    invariant
                        s <= k <= end,
                        s == args_start as usize,
                        l == args_len as usize,
                        end == (args_start as int) + (args_len as int),
                        end <= m,
                        0 <= i < n,
                        n == pool.nodes@.len(),
                        m == pool.args@.len(),
                        h == pool.hashes@.len(),
                        match pool.nodes@[i as int] {
                            TermNode::Op { args_start: a_s, args_len: a_l, .. } =>
                                a_s == args_start && a_l == args_len,
                            _ => false,
                        },
                        forall |j: int| (args_start as int) <= j && j < (k as int)
                            ==> (#[trigger] pool.args@[j] as int) < (i as int),
                    decreases end - k,
                {
                    if (pool.args[k] as usize) >= i {
                        assert((args_start as int) <= (k as int) && (k as int) < (args_start as int) + (args_len as int));
                        assert(!spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, i as int));
                        return false;
                    }
                    k += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    true
}

#[verifier::opaque]
pub open spec fn spec_arg(pool: &TermPool, start: u32, k: int) -> u32 {
    pool.args@[(start as int) + k]
}

pub proof fn lemma_op_wf(pool: &TermPool, id: u32)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, id as int),
{
    assert(spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, id as int));
}

pub proof fn lemma_op_child_lt(pool: &TermPool, id: u32, start: u32, len: u32, k: int)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
        match pool.nodes@[id as int] {
            TermNode::Op { args_start, args_len, .. } => args_start == start && args_len == len,
            _ => false,
        },
        0 <= k && k < (len as int),
    ensures
        (start as int) + (len as int) <= pool.args@.len(),
        spec_arg(pool, start, k) == pool.args@[(start as int) + k],
        (pool.args@[(start as int) + k] as int) < (id as int),
        (spec_arg(pool, start, k) as int) < (id as int),
{
    reveal(spec_arg);
    lemma_op_wf(pool, id);
    let idx = (start as int) + k;
    assert((pool.args@[idx] as int) < (id as int));
}

pub proof fn lemma_spec_arg_eq(pool: &TermPool, start: u32, k: int)
    ensures
        spec_arg(pool, start, k) == pool.args@[(start as int) + k],
{
    reveal(spec_arg);
}

#[verifier::opaque]
pub open spec fn spec_child_is_bound(bind_mask: u32, pos: int) -> bool {
    0 <= pos && pos < 32 && (((bind_mask >> (pos as u32)) & 1u32) != 0u32)
}

pub open spec fn spec_next_depth(bind_mask: u32, pos: int, cur: u32) -> u32 {
    if spec_child_is_bound(bind_mask, pos) && cur < u32::MAX {
        (cur + 1) as u32
    } else {
        cur
    }
}

#[inline(always)]
pub fn child_is_bound(bind_mask: u32, pos: u32) -> (res: bool)
    ensures
        res == spec_child_is_bound(bind_mask, pos as int),
{
    proof {
        reveal(spec_child_is_bound);
    }
    pos < 32 && ((bind_mask >> pos) & 1u32) != 0
}

pub open spec fn spec_terms_struct_eq(
    p1: &TermPool,
    id1: u32,
    p2: &TermPool,
    id2: u32,
) -> bool
    decreases id1,
{
    if !(spec_pool_wf(p1) && spec_pool_wf(p2)
        && (id1 as int) < p1.nodes@.len()
        && (id2 as int) < p2.nodes@.len())
    {
        false
    } else {
        match (p1.nodes@[id1 as int], p2.nodes@[id2 as int]) {
            (TermNode::ConstI64 { val: v1 }, TermNode::ConstI64 { val: v2 }) => v1 == v2,
            (TermNode::ConstSym { sym: s1 }, TermNode::ConstSym { sym: s2 }) => s1 == s2,
            (TermNode::BVar { idx: i1 }, TermNode::BVar { idx: i2 }) => i1 == i2,
            (TermNode::Meta { id: m1 }, TermNode::Meta { id: m2 }) => m1 == m2,
            (TermNode::Ref { hash_idx: h1 }, TermNode::Ref { hash_idx: h2 }) => {
                (h1 as int) < p1.hashes@.len()
                    && (h2 as int) < p2.hashes@.len()
                    && p1.hashes@[h1 as int]@ == p2.hashes@[h2 as int]@
            }
            (TermNode::CycleRef { member_idx: c1 }, TermNode::CycleRef { member_idx: c2 }) => {
                c1 == c2
            }
            (
                TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 },
                TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 },
            ) => {
                d1 == d2 && o1 == o2 && b1 == b2 && l1 == l2
                    && (forall |k: int| 0 <= k && k < (l1 as int) ==>
                        (spec_arg(p1, s1, k) as int) < (id1 as int)
                        && spec_terms_struct_eq(
                            p1,
                            #[trigger] spec_arg(p1, s1, k),
                            p2,
                            spec_arg(p2, s2, k),
                        ))
            }
            _ => false,
        }
    }
}

pub fn terms_struct_eq(p1: &TermPool, id1: u32, p2: &TermPool, id2: u32) -> (res: bool)
    requires
        spec_pool_wf(p1),
        spec_pool_wf(p2),
        (id1 as int) < p1.nodes@.len(),
        (id2 as int) < p2.nodes@.len(),
    ensures
        res == spec_terms_struct_eq(p1, id1, p2, id2),
    decreases id1,
{
    let n1 = p1.nodes[id1 as usize];
    let n2 = p2.nodes[id2 as usize];
    match (n1, n2) {
        (TermNode::ConstI64 { val: v1 }, TermNode::ConstI64 { val: v2 }) => v1 == v2,
        (TermNode::ConstSym { sym: s1 }, TermNode::ConstSym { sym: s2 }) => s1 == s2,
        (TermNode::BVar { idx: i1 }, TermNode::BVar { idx: i2 }) => i1 == i2,
        (TermNode::Meta { id: m1 }, TermNode::Meta { id: m2 }) => m1 == m2,
        (TermNode::Ref { hash_idx: h1 }, TermNode::Ref { hash_idx: h2 }) => {
            assert(spec_node_wf(p1.nodes@, p1.args@, p1.hashes@, id1 as int));
            assert(spec_node_wf(p2.nodes@, p2.args@, p2.hashes@, id2 as int));
            hashes_eq(&p1.hashes[h1 as usize], &p2.hashes[h2 as usize])
        }
        (TermNode::CycleRef { member_idx: c1 }, TermNode::CycleRef { member_idx: c2 }) => c1 == c2,
        (
            TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 },
            TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 },
        ) => {
            if d1 != d2 || o1 != o2 || b1 != b2 || l1 != l2 {
                return false;
            }
            proof {
                lemma_op_wf(p1, id1);
                lemma_op_wf(p2, id2);
            }
            let mut k: u32 = 0;
            while k < l1
                invariant
                    0 <= k <= l1,
                    l1 == l2,
                    d1 == d2 && o1 == o2 && b1 == b2,
                    spec_pool_wf(p1),
                    spec_pool_wf(p2),
                    (id1 as int) < p1.nodes@.len(),
                    (id2 as int) < p2.nodes@.len(),
                    p1.nodes@[id1 as int] == (TermNode::Op {
                        dialect: d1,
                        op: o1,
                        bind_mask: b1,
                        args_start: s1,
                        args_len: l1,
                    }),
                    p2.nodes@[id2 as int] == (TermNode::Op {
                        dialect: d2,
                        op: o2,
                        bind_mask: b2,
                        args_start: s2,
                        args_len: l2,
                    }),
                    (s1 as int) + (l1 as int) <= p1.args@.len(),
                    (s2 as int) + (l2 as int) <= p2.args@.len(),
                    forall |j: int| 0 <= j && j < (k as int) ==>
                        (spec_arg(p1, s1, j) as int) < (id1 as int)
                        && spec_terms_struct_eq(
                            p1,
                            #[trigger] spec_arg(p1, s1, j),
                            p2,
                            spec_arg(p2, s2, j),
                        ),
                decreases l1 - k,
            {
                let c1 = p1.args[(s1 as usize) + (k as usize)];
                let c2 = p2.args[(s2 as usize) + (k as usize)];
                proof {
                    lemma_op_child_lt(p1, id1, s1, l1, k as int);
                    lemma_op_child_lt(p2, id2, s2, l2, k as int);
                }
                if !terms_struct_eq(p1, c1, p2, c2) {
                    assert(!spec_terms_struct_eq(p1, c1, p2, c2));
                    assert(!spec_terms_struct_eq(p1, id1, p2, id2));
                    return false;
                }
                k += 1;
            }
            true
        }
        _ => false,
    }
}

pub open spec fn spec_lookup_env(env: Seq<(u32, u32)>, meta_id: u32) -> Option<u32>
    decreases env.len(),
{
    if env.len() == 0 {
        None
    } else if env[0].0 == meta_id {
        Some(env[0].1)
    } else {
        spec_lookup_env(env.skip(1), meta_id)
    }
}

pub fn lookup_env_slice(env: &[(u32, u32)], meta_id: u32) -> (res: Option<u32>)
    ensures
        res == spec_lookup_env(env@, meta_id),
{
    proof {
        assert(env@.skip(0) =~= env@);
    }
    let mut i: usize = 0;
    while i < env.len()
        invariant
            0 <= i <= env@.len(),
            spec_lookup_env(env@, meta_id) == spec_lookup_env(env@.skip(i as int), meta_id),
        decreases env@.len() - i,
    {
        assert(env@.skip(i as int)[0] == env@[i as int]);
        assert(env@.skip(i as int).skip(1) =~= env@.skip((i + 1) as int));
        if env[i].0 == meta_id {
            return Some(env[i].1);
        }
        i += 1;
    }
    None
}

pub open spec fn spec_env_wf(env: Seq<(u32, u32)>, nodes_len: nat) -> bool {
    forall |i: int| 0 <= i && i < env.len() ==> (env[i].1 as nat) < nodes_len
}

pub proof fn lemma_lookup_env_wf(env: Seq<(u32, u32)>, meta_id: u32, nodes_len: nat)
    requires
        spec_env_wf(env, nodes_len),
    ensures
        match spec_lookup_env(env, meta_id) {
            Some(tid) => (tid as int) < nodes_len,
            None => true,
        },
    decreases env.len(),
{
    if env.len() > 0 && env[0].0 != meta_id {
        lemma_lookup_env_wf(env.skip(1), meta_id, nodes_len);
    }
}

pub open spec fn spec_matches_inst(
    pats: &TermPool,
    pat_id: u32,
    terms: &TermPool,
    term_id: u32,
    env: Seq<(u32, u32)>,
) -> bool
    decreases pat_id,
{
    if !(spec_pool_wf(pats) && spec_pool_wf(terms)
        && (pat_id as int) < pats.nodes@.len()
        && (term_id as int) < terms.nodes@.len()
        && spec_env_wf(env, terms.nodes@.len()))
    {
        false
    } else {
        match pats.nodes@[pat_id as int] {
            TermNode::Op { dialect: pd, op: po, bind_mask: pb, args_start: ps, args_len: pl } => {
                match terms.nodes@[term_id as int] {
                    TermNode::Op { dialect: td, op: to, bind_mask: tb, args_start: ts, args_len: tl } => {
                        pd == td && po == to && pb == tb && pl == tl
                            && (forall |k: int| 0 <= k && k < (pl as int) ==>
                                (spec_arg(pats, ps, k) as int) < (pat_id as int)
                                && spec_matches_inst(
                                    pats,
                                    #[trigger] spec_arg(pats, ps, k),
                                    terms,
                                    spec_arg(terms, ts, k),
                                    env,
                                ))
                    }
                    _ => false,
                }
            }
            TermNode::Meta { id: m } => {
                match spec_lookup_env(env, m) {
                    Some(bound_id) => spec_terms_struct_eq(terms, bound_id, terms, term_id),
                    None => false,
                }
            }
            TermNode::ConstI64 { val: pv } => {
                match terms.nodes@[term_id as int] {
                    TermNode::ConstI64 { val: tv } => pv == tv,
                    _ => false,
                }
            }
            TermNode::ConstSym { sym: ps } => {
                match terms.nodes@[term_id as int] {
                    TermNode::ConstSym { sym: ts } => ps == ts,
                    _ => false,
                }
            }
            TermNode::BVar { idx: pi } => {
                match terms.nodes@[term_id as int] {
                    TermNode::BVar { idx: ti } => pi == ti,
                    _ => false,
                }
            }
            TermNode::Ref { hash_idx: ph } => {
                match terms.nodes@[term_id as int] {
                    TermNode::Ref { hash_idx: th } => {
                        (ph as int) < pats.hashes@.len()
                            && (th as int) < terms.hashes@.len()
                            && pats.hashes@[ph as int]@ == terms.hashes@[th as int]@
                    }
                    _ => false,
                }
            }
            TermNode::CycleRef { member_idx: pc } => {
                match terms.nodes@[term_id as int] {
                    TermNode::CycleRef { member_idx: tc } => pc == tc,
                    _ => false,
                }
            }
        }
    }
}

pub fn matches_inst(
    pats: &TermPool,
    pat_id: u32,
    terms: &TermPool,
    term_id: u32,
    env: &[(u32, u32)],
) -> (res: bool)
    requires
        spec_pool_wf(pats),
        spec_pool_wf(terms),
        (pat_id as int) < pats.nodes@.len(),
        (term_id as int) < terms.nodes@.len(),
        spec_env_wf(env@, terms.nodes@.len()),
    ensures
        res == spec_matches_inst(pats, pat_id, terms, term_id, env@),
    decreases pat_id,
{
    let pn = pats.nodes[pat_id as usize];
    let tn = terms.nodes[term_id as usize];
    match pn {
        TermNode::Meta { id: m } => {
            match lookup_env_slice(env, m) {
                Some(bound_id) => {
                    proof {
                        lemma_lookup_env_wf(env@, m, terms.nodes@.len());
                    }
                    terms_struct_eq(terms, bound_id, terms, term_id)
                }
                None => false,
            }
        }
        TermNode::ConstI64 { val: pv } => match tn {
            TermNode::ConstI64 { val: tv } => pv == tv,
            _ => false,
        },
        TermNode::ConstSym { sym: ps } => match tn {
            TermNode::ConstSym { sym: ts } => ps == ts,
            _ => false,
        },
        TermNode::BVar { idx: pi } => match tn {
            TermNode::BVar { idx: ti } => pi == ti,
            _ => false,
        },
        TermNode::Ref { hash_idx: ph } => match tn {
            TermNode::Ref { hash_idx: th } => {
                assert(spec_node_wf(pats.nodes@, pats.args@, pats.hashes@, pat_id as int));
                assert(spec_node_wf(terms.nodes@, terms.args@, terms.hashes@, term_id as int));
                hashes_eq(&pats.hashes[ph as usize], &terms.hashes[th as usize])
            }
            _ => false,
        },
        TermNode::CycleRef { member_idx: pc } => match tn {
            TermNode::CycleRef { member_idx: tc } => pc == tc,
            _ => false,
        },
        TermNode::Op { dialect: pd, op: po, bind_mask: pb, args_start: ps, args_len: pl } => {
            match tn {
                TermNode::Op { dialect: td, op: to, bind_mask: tb, args_start: ts, args_len: tl } => {
                    if pd != td || po != to || pb != tb || pl != tl {
                        return false;
                    }
                    proof {
                        lemma_op_wf(pats, pat_id);
                        lemma_op_wf(terms, term_id);
                    }
                    let mut k: u32 = 0;
                    while k < pl
                        invariant
                            0 <= k <= pl,
                            pl == tl,
                            pd == td && po == to && pb == tb,
                            spec_pool_wf(pats),
                            spec_pool_wf(terms),
                            (pat_id as int) < pats.nodes@.len(),
                            (term_id as int) < terms.nodes@.len(),
                            pats.nodes@[pat_id as int] == (TermNode::Op {
                                dialect: pd,
                                op: po,
                                bind_mask: pb,
                                args_start: ps,
                                args_len: pl,
                            }),
                            terms.nodes@[term_id as int] == (TermNode::Op {
                                dialect: td,
                                op: to,
                                bind_mask: tb,
                                args_start: ts,
                                args_len: tl,
                            }),
                            spec_env_wf(env@, terms.nodes@.len()),
                            (ps as int) + (pl as int) <= pats.args@.len(),
                            (ts as int) + (tl as int) <= terms.args@.len(),
                            forall |j: int| 0 <= j && j < (k as int) ==>
                                (spec_arg(pats, ps, j) as int) < (pat_id as int)
                                && spec_matches_inst(
                                    pats,
                                    #[trigger] spec_arg(pats, ps, j),
                                    terms,
                                    spec_arg(terms, ts, j),
                                    env@,
                                ),
                        decreases pl - k,
                    {
                        let pc = pats.args[(ps as usize) + (k as usize)];
                        let tc = terms.args[(ts as usize) + (k as usize)];
                        proof {
                            lemma_op_child_lt(pats, pat_id, ps, pl, k as int);
                            lemma_op_child_lt(terms, term_id, ts, tl, k as int);
                        }
                        if !matches_inst(pats, pc, terms, tc, env) {
                            assert(!spec_matches_inst(pats, pc, terms, tc, env@));
                            assert(!spec_matches_inst(pats, pat_id, terms, term_id, env@));
                            return false;
                        }
                        k += 1;
                    }
                    true
                }
                _ => false,
            }
        }
    }
}

/// Pure read-only check that `out_id` equals `src_id` with all free `BVar(idx >= cutoff)`
/// shifted up by `delta`.
pub open spec fn spec_is_shifted(
    pool: &TermPool,
    src_id: u32,
    delta: u32,
    cutoff: u32,
    out_id: u32,
) -> bool
    decreases src_id,
{
    if !(spec_pool_wf(pool)
        && (src_id as int) < pool.nodes@.len()
        && (out_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match pool.nodes@[src_id as int] {
            TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 } => {
                match pool.nodes@[out_id as int] {
                    TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 } => {
                        d1 == d2 && o1 == o2 && b1 == b2 && l1 == l2
                            && (forall |k: int| 0 <= k && k < (l1 as int) && #[trigger] spec_child_is_bound(b1, k) ==>
                                cutoff < u32::MAX)
                            && (forall |k: int| 0 <= k && k < (l1 as int) ==>
                                (spec_arg(pool, s1, k) as int) < (src_id as int)
                                    && spec_is_shifted(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, k),
                                        delta,
                                        spec_next_depth(b1, k, cutoff),
                                        spec_arg(pool, s2, k),
                                    ))
                    }
                    _ => false,
                }
            }
            TermNode::ConstI64 { val: v1 } => match pool.nodes@[out_id as int] {
                TermNode::ConstI64 { val: v2 } => v1 == v2,
                _ => false,
            },
            TermNode::ConstSym { sym: s1 } => match pool.nodes@[out_id as int] {
                TermNode::ConstSym { sym: s2 } => s1 == s2,
                _ => false,
            },
            TermNode::Meta { id: m1 } => match pool.nodes@[out_id as int] {
                TermNode::Meta { id: m2 } => m1 == m2,
                _ => false,
            },
            TermNode::Ref { hash_idx: h1 } => match pool.nodes@[out_id as int] {
                TermNode::Ref { hash_idx: h2 } => {
                    (h1 as int) < pool.hashes@.len()
                        && (h2 as int) < pool.hashes@.len()
                        && pool.hashes@[h1 as int]@ == pool.hashes@[h2 as int]@
                }
                _ => false,
            },
            TermNode::CycleRef { member_idx: c1 } => match pool.nodes@[out_id as int] {
                TermNode::CycleRef { member_idx: c2 } => c1 == c2,
                _ => false,
            },
            TermNode::BVar { idx: i1 } => match pool.nodes@[out_id as int] {
                TermNode::BVar { idx: i2 } => {
                    if i1 < cutoff {
                        i2 == i1
                    } else {
                        (i1 as int) + (delta as int) <= u32::MAX as int && i2 == i1 + delta
                    }
                }
                _ => false,
            },
        }
    }
}

pub proof fn lemma_is_shifted_op(
    pool: &TermPool,
    src_id: u32,
    delta: u32,
    cutoff: u32,
    out_id: u32,
    d: u32,
    o: u32,
    b: u32,
    s1: u32,
    s2: u32,
    l: u32,
)
    requires
        spec_pool_wf(pool),
        (src_id as int) < pool.nodes@.len(),
        (out_id as int) < pool.nodes@.len(),
        pool.nodes@[src_id as int] == (TermNode::Op {
            dialect: d,
            op: o,
            bind_mask: b,
            args_start: s1,
            args_len: l,
        }),
        pool.nodes@[out_id as int] == (TermNode::Op {
            dialect: d,
            op: o,
            bind_mask: b,
            args_start: s2,
            args_len: l,
        }),
        forall |j: int| 0 <= j && j < (l as int) && #[trigger] spec_child_is_bound(b, j) ==>
            cutoff < u32::MAX,
        forall |j: int| 0 <= j && j < (l as int) ==>
            (spec_arg(pool, s1, j) as int) < (src_id as int)
                && spec_is_shifted(
                    pool,
                    #[trigger] spec_arg(pool, s1, j),
                    delta,
                    spec_next_depth(b, j, cutoff),
                    spec_arg(pool, s2, j),
                ),
    ensures
        spec_is_shifted(pool, src_id, delta, cutoff, out_id),
{
    assert forall |k: int| 0 <= k && k < (l as int) && #[trigger] spec_child_is_bound(b, k) implies
        cutoff < u32::MAX by {};
    assert forall |k: int| 0 <= k && k < (l as int) implies
        (spec_arg(pool, s1, k) as int) < (src_id as int)
            && spec_is_shifted(
                pool,
                #[trigger] spec_arg(pool, s1, k),
                delta,
                spec_next_depth(b, k, cutoff),
                spec_arg(pool, s2, k),
            ) by {
        let _x = spec_arg(pool, s1, k);
    };
}

pub fn is_shifted(
    pool: &TermPool,
    src_id: u32,
    delta: u32,
    cutoff: u32,
    out_id: u32,
) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (src_id as int) < pool.nodes@.len(),
        (out_id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_shifted(pool, src_id, delta, cutoff, out_id),
    decreases src_id,
{
    let n1 = pool.nodes[src_id as usize];
    let n2 = pool.nodes[out_id as usize];
    match n1 {
        TermNode::ConstI64 { val: v1 } => match n2 {
            TermNode::ConstI64 { val: v2 } => v1 == v2,
            _ => false,
        },
        TermNode::ConstSym { sym: s1 } => match n2 {
            TermNode::ConstSym { sym: s2 } => s1 == s2,
            _ => false,
        },
        TermNode::Meta { id: m1 } => match n2 {
            TermNode::Meta { id: m2 } => m1 == m2,
            _ => false,
        },
        TermNode::Ref { hash_idx: h1 } => match n2 {
            TermNode::Ref { hash_idx: h2 } => {
                assert(spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, src_id as int));
                assert(spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, out_id as int));
                hashes_eq(&pool.hashes[h1 as usize], &pool.hashes[h2 as usize])
            }
            _ => false,
        },
        TermNode::CycleRef { member_idx: c1 } => match n2 {
            TermNode::CycleRef { member_idx: c2 } => c1 == c2,
            _ => false,
        },
        TermNode::BVar { idx: i1 } => match n2 {
            TermNode::BVar { idx: i2 } => {
                if i1 < cutoff {
                    i2 == i1
                } else {
                    match i1.checked_add(delta) {
                        Some(sum) => i2 == sum,
                        None => false,
                    }
                }
            }
            _ => false,
        },
        TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 } => {
            match n2 {
                TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 } => {
                    if d1 != d2 || o1 != o2 || b1 != b2 || l1 != l2 {
                        return false;
                    }
                    proof {
                        lemma_op_wf(pool, src_id);
                        lemma_op_wf(pool, out_id);
                    }
                    let mut k: u32 = 0;
                    while k < l1
                        invariant
                            0 <= k <= l1,
                            l1 == l2,
                            d1 == d2 && o1 == o2 && b1 == b2,
                            spec_pool_wf(pool),
                            (src_id as int) < pool.nodes@.len(),
                            (out_id as int) < pool.nodes@.len(),
                            pool.nodes@[src_id as int] == (TermNode::Op {
                                dialect: d1,
                                op: o1,
                                bind_mask: b1,
                                args_start: s1,
                                args_len: l1,
                            }),
                            pool.nodes@[out_id as int] == (TermNode::Op {
                                dialect: d2,
                                op: o2,
                                bind_mask: b2,
                                args_start: s2,
                                args_len: l2,
                            }),
                            (s1 as int) + (l1 as int) <= pool.args@.len(),
                            (s2 as int) + (l2 as int) <= pool.args@.len(),
                            forall |j: int| 0 <= j && j < (k as int) && #[trigger] spec_child_is_bound(b1, j) ==>
                                cutoff < u32::MAX,
                            forall |j: int| 0 <= j && j < (k as int) ==>
                                (spec_arg(pool, s1, j) as int) < (src_id as int)
                                    && spec_is_shifted(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, j),
                                        delta,
                                        spec_next_depth(b1, j, cutoff),
                                        spec_arg(pool, s2, j),
                                    ),
                        decreases l1 - k,
                    {
                        let is_bnd = child_is_bound(b1, k);
                        let next_cut = if is_bnd {
                            if cutoff == u32::MAX {
                                assert(!spec_is_shifted(pool, src_id, delta, cutoff, out_id)) by {
                                    lemma_op_child_lt(pool, src_id, s1, l1, k as int);
                                    assert(spec_arg(pool, s1, k as int) == pool.args@[(s1 as int) + (k as int)]);
                                };
                                return false;
                            }
                            cutoff + 1
                        } else {
                            cutoff
                        };
                        let c1 = pool.args[(s1 as usize) + (k as usize)];
                        let c2 = pool.args[(s2 as usize) + (k as usize)];
                        proof {
                            lemma_op_child_lt(pool, src_id, s1, l1, k as int);
                            lemma_op_child_lt(pool, out_id, s2, l2, k as int);
                            assert(c1 == spec_arg(pool, s1, k as int));
                            assert(c2 == spec_arg(pool, s2, k as int));
                            assert(next_cut == spec_next_depth(b1, k as int, cutoff));
                        }
                        if !is_shifted(pool, c1, delta, next_cut, c2) {
                            proof {
                                assert(!spec_is_shifted(pool, src_id, delta, cutoff, out_id)) by {
                                    reveal_with_fuel(spec_is_shifted, 2);
                                    assert(spec_arg(pool, s1, k as int) == c1);
                                    assert(spec_arg(pool, s2, k as int) == c2);
                                    assert(0 <= (k as int) && (k as int) < (l1 as int));
                                    assert(!spec_is_shifted(
                                        pool,
                                        spec_arg(pool, s1, k as int),
                                        delta,
                                        spec_next_depth(b1, k as int, cutoff),
                                        spec_arg(pool, s2, k as int),
                                    ));
                                };
                            }
                            return false;
                        }
                        proof {
                            assert forall |j: int| 0 <= j && j < ((k + 1) as int) && #[trigger] spec_child_is_bound(b1, j) implies
                                cutoff < u32::MAX by {};
                            assert forall |j: int| 0 <= j && j < ((k + 1) as int) implies
                                (spec_arg(pool, s1, j) as int) < (src_id as int)
                                    && spec_is_shifted(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, j),
                                        delta,
                                        spec_next_depth(b1, j, cutoff),
                                        spec_arg(pool, s2, j),
                                    ) by {
                                if j < (k as int) {
                                    let _x = spec_arg(pool, s1, j);
                                } else {
                                    assert(j == k as int);
                                }
                            };
                        }
                        k += 1;
                    }
                    proof {
                        lemma_is_shifted_op(pool, src_id, delta, cutoff, out_id, d1, o1, b1, s1, s2, l1);
                    }
                    true
                }
                _ => false,
            }
        }
    }
}

/// Pure read-only check that `out_id` is the capture-avoiding substitution of `arg_id`
/// for `BVar(depth)` in `body_id` (with `BVar > depth` shifted down by 1, and `arg_id`
/// shifted up by `depth`).
pub open spec fn spec_is_subst_bvar(
    pool: &TermPool,
    body_id: u32,
    arg_id: u32,
    depth: u32,
    out_id: u32,
) -> bool
    decreases body_id,
{
    if !(spec_pool_wf(pool)
        && (body_id as int) < pool.nodes@.len()
        && (arg_id as int) < pool.nodes@.len()
        && (out_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match pool.nodes@[body_id as int] {
            TermNode::BVar { idx } => {
                if idx == depth {
                    spec_is_shifted(pool, arg_id, depth, 0, out_id)
                } else if idx < depth {
                    match pool.nodes@[out_id as int] {
                        TermNode::BVar { idx: oidx } => oidx == idx,
                        _ => false,
                    }
                } else {
                    match pool.nodes@[out_id as int] {
                        TermNode::BVar { idx: oidx } => oidx == idx - 1,
                        _ => false,
                    }
                }
            }
            TermNode::ConstI64 { val: v1 } => match pool.nodes@[out_id as int] {
                TermNode::ConstI64 { val: v2 } => v1 == v2,
                _ => false,
            },
            TermNode::ConstSym { sym: s1 } => match pool.nodes@[out_id as int] {
                TermNode::ConstSym { sym: s2 } => s1 == s2,
                _ => false,
            },
            TermNode::Meta { id: m1 } => match pool.nodes@[out_id as int] {
                TermNode::Meta { id: m2 } => m1 == m2,
                _ => false,
            },
            TermNode::Ref { hash_idx: h1 } => match pool.nodes@[out_id as int] {
                TermNode::Ref { hash_idx: h2 } => {
                    (h1 as int) < pool.hashes@.len()
                        && (h2 as int) < pool.hashes@.len()
                        && pool.hashes@[h1 as int]@ == pool.hashes@[h2 as int]@
                }
                _ => false,
            },
            TermNode::CycleRef { member_idx: c1 } => match pool.nodes@[out_id as int] {
                TermNode::CycleRef { member_idx: c2 } => c1 == c2,
                _ => false,
            },
            TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 } => {
                match pool.nodes@[out_id as int] {
                    TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 } => {
                        d1 == d2 && o1 == o2 && b1 == b2 && l1 == l2
                            && (forall |k: int| 0 <= k && k < (l1 as int) && #[trigger] spec_child_is_bound(b1, k) ==>
                                depth < u32::MAX)
                            && (forall |k: int| 0 <= k && k < (l1 as int) ==>
                                (spec_arg(pool, s1, k) as int) < (body_id as int)
                                    && spec_is_subst_bvar(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, k),
                                        arg_id,
                                        spec_next_depth(b1, k, depth),
                                        spec_arg(pool, s2, k),
                                    ))
                    }
                    _ => false,
                }
            }
        }
    }
}

pub proof fn lemma_is_subst_bvar_op(
    pool: &TermPool,
    body_id: u32,
    arg_id: u32,
    depth: u32,
    out_id: u32,
    d: u32,
    o: u32,
    b: u32,
    s1: u32,
    s2: u32,
    l: u32,
)
    requires
        spec_pool_wf(pool),
        (body_id as int) < pool.nodes@.len(),
        (arg_id as int) < pool.nodes@.len(),
        (out_id as int) < pool.nodes@.len(),
        pool.nodes@[body_id as int] == (TermNode::Op {
            dialect: d,
            op: o,
            bind_mask: b,
            args_start: s1,
            args_len: l,
        }),
        pool.nodes@[out_id as int] == (TermNode::Op {
            dialect: d,
            op: o,
            bind_mask: b,
            args_start: s2,
            args_len: l,
        }),
        forall |j: int| 0 <= j && j < (l as int) && #[trigger] spec_child_is_bound(b, j) ==>
            depth < u32::MAX,
        forall |j: int| 0 <= j && j < (l as int) ==>
            (spec_arg(pool, s1, j) as int) < (body_id as int)
                && spec_is_subst_bvar(
                    pool,
                    #[trigger] spec_arg(pool, s1, j),
                    arg_id,
                    spec_next_depth(b, j, depth),
                    spec_arg(pool, s2, j),
                ),
    ensures
        spec_is_subst_bvar(pool, body_id, arg_id, depth, out_id),
{
    assert forall |k: int| 0 <= k && k < (l as int) && #[trigger] spec_child_is_bound(b, k) implies
        depth < u32::MAX by {};
    assert forall |k: int| 0 <= k && k < (l as int) implies
        (spec_arg(pool, s1, k) as int) < (body_id as int)
            && spec_is_subst_bvar(
                pool,
                #[trigger] spec_arg(pool, s1, k),
                arg_id,
                spec_next_depth(b, k, depth),
                spec_arg(pool, s2, k),
            ) by {
        let _x = spec_arg(pool, s1, k);
    };
}

pub fn is_subst_bvar(
    pool: &TermPool,
    body_id: u32,
    arg_id: u32,
    depth: u32,
    out_id: u32,
) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (body_id as int) < pool.nodes@.len(),
        (arg_id as int) < pool.nodes@.len(),
        (out_id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_subst_bvar(pool, body_id, arg_id, depth, out_id),
    decreases body_id,
{
    let bn = pool.nodes[body_id as usize];
    let on = pool.nodes[out_id as usize];
    match bn {
        TermNode::BVar { idx } => {
            if idx == depth {
                is_shifted(pool, arg_id, depth, 0, out_id)
            } else if idx < depth {
                match on {
                    TermNode::BVar { idx: oidx } => oidx == idx,
                    _ => false,
                }
            } else {
                match on {
                    TermNode::BVar { idx: oidx } => oidx == idx - 1,
                    _ => false,
                }
            }
        }
        TermNode::ConstI64 { val: v1 } => match on {
            TermNode::ConstI64 { val: v2 } => v1 == v2,
            _ => false,
        },
        TermNode::ConstSym { sym: s1 } => match on {
            TermNode::ConstSym { sym: s2 } => s1 == s2,
            _ => false,
        },
        TermNode::Meta { id: m1 } => match on {
            TermNode::Meta { id: m2 } => m1 == m2,
            _ => false,
        },
        TermNode::Ref { hash_idx: h1 } => match on {
            TermNode::Ref { hash_idx: h2 } => {
                assert(spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, body_id as int));
                assert(spec_node_wf(pool.nodes@, pool.args@, pool.hashes@, out_id as int));
                hashes_eq(&pool.hashes[h1 as usize], &pool.hashes[h2 as usize])
            }
            _ => false,
        },
        TermNode::CycleRef { member_idx: c1 } => match on {
            TermNode::CycleRef { member_idx: c2 } => c1 == c2,
            _ => false,
        },
        TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 } => {
            match on {
                TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 } => {
                    if d1 != d2 || o1 != o2 || b1 != b2 || l1 != l2 {
                        return false;
                    }
                    proof {
                        lemma_op_wf(pool, body_id);
                        lemma_op_wf(pool, out_id);
                    }
                    let mut k: u32 = 0;
                    while k < l1
                        invariant
                            0 <= k <= l1,
                            l1 == l2,
                            d1 == d2 && o1 == o2 && b1 == b2,
                            spec_pool_wf(pool),
                            (body_id as int) < pool.nodes@.len(),
                            (arg_id as int) < pool.nodes@.len(),
                            (out_id as int) < pool.nodes@.len(),
                            pool.nodes@[body_id as int] == (TermNode::Op {
                                dialect: d1,
                                op: o1,
                                bind_mask: b1,
                                args_start: s1,
                                args_len: l1,
                            }),
                            pool.nodes@[out_id as int] == (TermNode::Op {
                                dialect: d2,
                                op: o2,
                                bind_mask: b2,
                                args_start: s2,
                                args_len: l2,
                            }),
                            (s1 as int) + (l1 as int) <= pool.args@.len(),
                            (s2 as int) + (l2 as int) <= pool.args@.len(),
                            forall |j: int| 0 <= j && j < (k as int) && #[trigger] spec_child_is_bound(b1, j) ==>
                                depth < u32::MAX,
                            forall |j: int| 0 <= j && j < (k as int) ==>
                                (spec_arg(pool, s1, j) as int) < (body_id as int)
                                    && spec_is_subst_bvar(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, j),
                                        arg_id,
                                        spec_next_depth(b1, j, depth),
                                        spec_arg(pool, s2, j),
                                    ),
                        decreases l1 - k,
                    {
                        let is_bnd = child_is_bound(b1, k);
                        let next_d = if is_bnd {
                            if depth == u32::MAX {
                                assert(!spec_is_subst_bvar(pool, body_id, arg_id, depth, out_id)) by {
                                    lemma_op_child_lt(pool, body_id, s1, l1, k as int);
                                    assert(spec_arg(pool, s1, k as int) == pool.args@[(s1 as int) + (k as int)]);
                                };
                                return false;
                            }
                            depth + 1
                        } else {
                            depth
                        };
                        let bc = pool.args[(s1 as usize) + (k as usize)];
                        let oc = pool.args[(s2 as usize) + (k as usize)];
                        proof {
                            lemma_op_child_lt(pool, body_id, s1, l1, k as int);
                            lemma_op_child_lt(pool, out_id, s2, l2, k as int);
                            assert(bc == spec_arg(pool, s1, k as int));
                            assert(oc == spec_arg(pool, s2, k as int));
                            assert(next_d == spec_next_depth(b1, k as int, depth));
                        }
                        if !is_subst_bvar(pool, bc, arg_id, next_d, oc) {
                            proof {
                                assert(spec_arg(pool, s1, k as int) == bc);
                                assert(spec_arg(pool, s2, k as int) == oc);
                                assert(!spec_is_subst_bvar(
                                    pool,
                                    spec_arg(pool, s1, k as int),
                                    arg_id,
                                    spec_next_depth(b1, k as int, depth),
                                    spec_arg(pool, s2, k as int),
                                ));
                            }
                            return false;
                        }
                        proof {
                            assert forall |j: int| 0 <= j && j < ((k + 1) as int) && #[trigger] spec_child_is_bound(b1, j) implies
                                depth < u32::MAX by {};
                            assert forall |j: int| 0 <= j && j < ((k + 1) as int) implies
                                (spec_arg(pool, s1, j) as int) < (body_id as int)
                                    && spec_is_subst_bvar(
                                        pool,
                                        #[trigger] spec_arg(pool, s1, j),
                                        arg_id,
                                        spec_next_depth(b1, j, depth),
                                        spec_arg(pool, s2, j),
                                    ) by {
                                if j < (k as int) {
                                    let _x = spec_arg(pool, s1, j);
                                } else {
                                    assert(j == k as int);
                                }
                            };
                        }
                        k += 1;
                    }
                    proof {
                        lemma_is_subst_bvar_op(pool, body_id, arg_id, depth, out_id, d1, o1, b1, s1, s2, l1);
                    }
                    true
                }
                _ => false,
            }
        }
    }
}

impl TermPool {
    pub fn new() -> (p: Self)
        ensures
            spec_pool_wf(&p),
            p.nodes@.len() == 0,
            p.hashes@.len() == 0,
    {
        TermPool { nodes: Vec::new(), args: Vec::new(), hashes: Vec::new() }
    }

    pub fn push_leaf(&mut self, node: TermNode) -> (res: Option<u32>)
        requires
            spec_pool_wf(old(self)),
            !(node matches TermNode::Op { .. }),
            match node {
                TermNode::Ref { hash_idx } => (hash_idx as int) < old(self).hashes@.len(),
                _ => true,
            },
        ensures
            spec_pool_wf(final(self)),
            final(self).hashes@ == old(self).hashes@,
            match res {
                Some(id) => (id as int) < final(self).nodes@.len()
                    && final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && (id as int) == old(self).nodes@.len()
                    && final(self).nodes@[id as int] == node
                    && final(self).args@ == old(self).args@
                    && (forall |i: int| 0 <= i && i < old(self).nodes@.len()
                        ==> final(self).nodes@[i] == old(self).nodes@[i]),
                None => final(self).nodes@ == old(self).nodes@ && final(self).args@ == old(self).args@,
            },
    {
        if self.nodes.len() >= u32::MAX as usize {
            return None;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        proof {
            assert forall |idx: int| 0 <= idx && idx < self.nodes@.len()
                implies #[trigger] spec_node_wf(self.nodes@, self.args@, self.hashes@, idx) by {
                if idx < (id as int) {
                    assert(spec_node_wf(old(self).nodes@, old(self).args@, old(self).hashes@, idx));
                }
            };
        }
        Some(id)
    }

    /// Appends a content-addressed 32-byte BLAKE3 hash reference `TermNode::Ref`.
    pub fn push_ref(&mut self, hash: [u8; 32]) -> (res: Option<u32>)
        requires
            spec_pool_wf(old(self)),
        ensures
            spec_pool_wf(final(self)),
            match res {
                Some(id) => (id as int) < final(self).nodes@.len()
                    && final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && (id as int) == old(self).nodes@.len()
                    && final(self).hashes@.len() == old(self).hashes@.len() + 1
                    && final(self).nodes@[id as int] == (TermNode::Ref {
                        hash_idx: old(self).hashes@.len() as u32,
                    })
                    && final(self).hashes@[old(self).hashes@.len() as int] == hash
                    && final(self).args@ == old(self).args@
                    && (forall |i: int| 0 <= i && i < old(self).nodes@.len()
                        ==> final(self).nodes@[i] == old(self).nodes@[i])
                    && (forall |h: int| 0 <= h && h < old(self).hashes@.len()
                        ==> final(self).hashes@[h] == old(self).hashes@[h]),
                None => final(self).nodes@ == old(self).nodes@
                    && final(self).args@ == old(self).args@
                    && final(self).hashes@ == old(self).hashes@,
            },
    {
        if self.nodes.len() >= u32::MAX as usize || self.hashes.len() >= u32::MAX as usize {
            return None;
        }
        let hash_idx = self.hashes.len() as u32;
        self.hashes.push(hash);
        let id = self.nodes.len() as u32;
        self.nodes.push(TermNode::Ref { hash_idx });
        proof {
            assert forall |idx: int| 0 <= idx && idx < self.nodes@.len()
                implies #[trigger] spec_node_wf(self.nodes@, self.args@, self.hashes@, idx) by {
                if idx < (id as int) {
                    assert(spec_node_wf(old(self).nodes@, old(self).args@, old(self).hashes@, idx));
                }
            };
        }
        Some(id)
    }

    pub fn push_op(
        &mut self,
        dialect: u32,
        op: u32,
        bind_mask: u32,
        children: &[u32],
    ) -> (res: Option<u32>)
        requires
            spec_pool_wf(old(self)),
            forall |k: int| 0 <= k && k < children@.len()
                ==> (children@[k] as int) < old(self).nodes@.len(),
        ensures
            spec_pool_wf(final(self)),
            final(self).hashes@ == old(self).hashes@,
            match res {
                Some(id) => (id as int) < final(self).nodes@.len()
                    && final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && (id as int) == old(self).nodes@.len()
                    && final(self).args@.len() == old(self).args@.len() + children@.len()
                    && final(self).nodes@[id as int] == (TermNode::Op {
                        dialect,
                        op,
                        bind_mask,
                        args_start: old(self).args@.len() as u32,
                        args_len: children@.len() as u32,
                    })
                    && (forall |i: int| 0 <= i && i < old(self).nodes@.len()
                        ==> final(self).nodes@[i] == old(self).nodes@[i])
                    && (forall |j: int| 0 <= j && j < old(self).args@.len()
                        ==> final(self).args@[j] == old(self).args@[j])
                    && (forall |j: int| 0 <= j && j < children@.len()
                        ==> final(self).args@[old(self).args@.len() + j] == children@[j]),
                None => final(self).nodes@ == old(self).nodes@ && final(self).args@ == old(self).args@,
            },
    {
        if self.nodes.len() >= u32::MAX as usize {
            return None;
        }
        if children.len() > (u32::MAX as usize) - self.args.len() {
            return None;
        }
        let args_start = self.args.len() as u32;
        let args_len = children.len() as u32;
        let mut i: usize = 0;
        while i < children.len()
            invariant
                0 <= i <= children@.len(),
                (args_start as int) == old(self).args@.len(),
                self.nodes@ == old(self).nodes@,
                self.hashes@ == old(self).hashes@,
                self.args@.len() == (args_start as int) + i,
                forall |j: int| 0 <= j && j < (args_start as int)
                    ==> self.args@[j] == old(self).args@[j],
                forall |j: int| 0 <= j && j < i
                    ==> self.args@[(args_start as int) + j] == children@[j],
            decreases children@.len() - i,
        {
            self.args.push(children[i]);
            i += 1;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        });
        assert forall |idx: int| 0 <= idx && idx < self.nodes@.len()
            implies #[trigger] spec_node_wf(self.nodes@, self.args@, self.hashes@, idx) by {
            if idx < (id as int) {
                assert(self.nodes@[idx] == old(self).nodes@[idx]);
                assert(spec_node_wf(old(self).nodes@, old(self).args@, old(self).hashes@, idx));
            } else {
                assert forall |k: int|
                    (args_start as int) <= k && k < (args_start as int) + (args_len as int)
                    implies (#[trigger] self.args@[k] as int) < idx by {
                    let pos = k - (args_start as int);
                    assert(self.args@[k] == children@[pos]);
                };
            }
        };
        Some(id)
    }

    pub fn shift_bvar(&mut self, src_id: u32, delta: u32, cutoff: u32, depth: usize) -> (res: Option<u32>)
        requires
            spec_pool_wf(old(self)),
            (src_id as int) < old(self).nodes@.len(),
            depth <= MAX_TERM_DEPTH,
        ensures
            spec_pool_wf(final(self)),
            final(self).nodes@.len() >= old(self).nodes@.len(),
            final(self).args@.len() >= old(self).args@.len(),
            final(self).hashes@ == old(self).hashes@,
            forall |i: int| 0 <= i && i < old(self).nodes@.len() ==> final(self).nodes@[i] == old(self).nodes@[i],
            forall |j: int| 0 <= j && j < old(self).args@.len() ==> final(self).args@[j] == old(self).args@[j],
            match res {
                Some(out_id) => (out_id as int) < final(self).nodes@.len()
                    && spec_is_shifted(final(self), src_id, delta, cutoff, out_id),
                None => true,
            },
        decreases MAX_TERM_DEPTH - depth,
    {
        if delta == 0 {
            // Fast path: identity shift still needs proof or just recurse if depth allows;
            // actually recursing when depth < MAX_TERM_DEPTH or checking is_shifted is clean,
            // let's recurse uniformly so spec_is_shifted holds trivially without a separate lemma.
        }
        let node = self.nodes[src_id as usize];
        match node {
            TermNode::ConstI64 { .. }
            | TermNode::ConstSym { .. }
            | TermNode::Meta { .. }
            | TermNode::Ref { .. }
            | TermNode::CycleRef { .. } => {
                assert(spec_node_wf(self.nodes@, self.args@, self.hashes@, src_id as int));
                self.push_leaf(node)
            }
            TermNode::BVar { idx } => {
                if idx < cutoff {
                    self.push_leaf(TermNode::BVar { idx })
                } else {
                    match idx.checked_add(delta) {
                        Some(new_idx) => self.push_leaf(TermNode::BVar { idx: new_idx }),
                        None => None,
                    }
                }
            }
            TermNode::Op { dialect, op, bind_mask, args_start, args_len } => {
                if depth >= MAX_TERM_DEPTH {
                    return None;
                }
                proof {
                    lemma_op_wf(self, src_id);
                }
                let mut new_children: Vec<u32> = Vec::with_capacity(args_len as usize);
                let mut k: u32 = 0;
                while k < args_len
                    invariant
                        0 <= k <= args_len,
                        spec_pool_wf(self),
                        spec_pool_extends(old(self), self),
                        self.hashes@ == old(self).hashes@,
                        (src_id as int) < old(self).nodes@.len(),
                        old(self).nodes@[src_id as int] == (TermNode::Op {
                            dialect,
                            op,
                            bind_mask,
                            args_start,
                            args_len,
                        }),
                        self.nodes@[src_id as int] == node,
                        (args_start as int) + (args_len as int) <= old(self).args@.len(),
                        new_children@.len() == k as int,
                        depth < MAX_TERM_DEPTH,
                        forall |j: int| 0 <= j && j < (k as int) ==>
                            (#[trigger] new_children@[j] as int) < self.nodes@.len(),
                        forall |j: int| 0 <= j && j < (k as int) && #[trigger] spec_child_is_bound(bind_mask, j) ==>
                            cutoff < u32::MAX,
                        forall |j: int| 0 <= j && j < (k as int) ==>
                            (spec_arg(old(self), args_start, j) as int) < (src_id as int)
                            && spec_is_shifted(
                                self,
                                #[trigger] spec_arg(old(self), args_start, j),
                                delta,
                                spec_next_depth(bind_mask, j, cutoff),
                                new_children@[j],
                            ),
                    decreases args_len - k,
                {
                    let is_bnd = child_is_bound(bind_mask, k);
                    let next_cut = if is_bnd {
                        if cutoff == u32::MAX {
                            return None;
                        }
                        cutoff + 1
                    } else {
                        cutoff
                    };
                    let c_src = self.args[(args_start as usize) + (k as usize)];
                    let ghost snap_pool = *self;
                    proof {
                        lemma_op_child_lt(old(self), src_id, args_start, args_len, k as int);
                        assert(c_src == spec_arg(old(self), args_start, k as int));
                        assert(next_cut == spec_next_depth(bind_mask, k as int, cutoff));
                    }
                    let c_out = match self.shift_bvar(c_src, delta, next_cut, depth + 1) {
                        Some(id) => id,
                        None => return None,
                    };
                    proof {
                        assert forall |j: int| 0 <= j && j < (k as int) implies
                            (#[trigger] new_children@[j] as int) < self.nodes@.len()
                            && spec_is_shifted(
                                self,
                                spec_arg(old(self), args_start, j),
                                delta,
                                spec_next_depth(bind_mask, j, cutoff),
                                new_children@[j],
                            ) by {
                            let nc = spec_next_depth(bind_mask, j, cutoff);
                            let old_c = spec_arg(old(self), args_start, j);
                            assert(old_c == spec_arg(&snap_pool, args_start, j)) by {
                                reveal(spec_arg);
                            };
                            assert((new_children@[j] as int) < snap_pool.nodes@.len());
                            lemma_is_shifted_extend(
                                &snap_pool,
                                self,
                                old_c,
                                delta,
                                nc,
                                new_children@[j],
                            );
                        };
                    }
                    new_children.push(c_out);
                    proof {
                        assert forall |j: int| 0 <= j && j < ((k + 1) as int) && #[trigger] spec_child_is_bound(bind_mask, j) implies
                            cutoff < u32::MAX by {};
                        assert forall |j: int| 0 <= j && j < ((k + 1) as int) implies
                            (#[trigger] new_children@[j] as int) < self.nodes@.len()
                            && (spec_arg(old(self), args_start, j) as int) < (src_id as int)
                            && spec_is_shifted(
                                self,
                                #[trigger] spec_arg(old(self), args_start, j),
                                delta,
                                spec_next_depth(bind_mask, j, cutoff),
                                new_children@[j],
                            ) by {
                            if j < (k as int) {
                                let _x = spec_arg(old(self), args_start, j);
                                let _y = new_children@[j];
                            } else {
                                assert(j == k as int);
                                assert(new_children@[k as int] == c_out);
                            }
                        };
                    }
                    k += 1;
                }
                let ghost before_op = *self;
                let children_slice = new_children.as_slice();
                let res = self.push_op(dialect, op, bind_mask, children_slice);
            proof {
                if let Some(oid) = res {
                    let ghost out_start = before_op.args@.len() as u32;
                    assert forall |j: int| 0 <= j && j < (args_len as int) && #[trigger] spec_child_is_bound(bind_mask, j) implies
                        cutoff < u32::MAX by {};
                    assert forall |j: int| 0 <= j && j < (args_len as int) implies
                        (spec_arg(self, args_start, j) as int) < (src_id as int)
                        && spec_is_shifted(
                            self,
                            #[trigger] spec_arg(self, args_start, j),
                            delta,
                            spec_next_depth(bind_mask, j, cutoff),
                            spec_arg(self, out_start, j),
                        ) by {
                        let nc = spec_next_depth(bind_mask, j, cutoff);
                        let old_c = spec_arg(old(self), args_start, j);
                        assert(old_c == spec_arg(&before_op, args_start, j)) by {
                            reveal(spec_arg);
                        };
                        assert(old_c == spec_arg(self, args_start, j)) by {
                            reveal(spec_arg);
                        };
                        assert(spec_arg(self, out_start, j) == self.args@[(before_op.args@.len() as int) + j]) by {
                            reveal(spec_arg);
                        };
                        assert(spec_arg(self, out_start, j) == new_children@[j]);
                        assert((new_children@[j] as int) < before_op.nodes@.len());
                        lemma_is_shifted_extend(
                            &before_op,
                            self,
                            old_c,
                            delta,
                            nc,
                            new_children@[j],
                        );
                    };
                    lemma_is_shifted_op(
                        self,
                        src_id,
                        delta,
                        cutoff,
                        oid,
                        dialect,
                        op,
                        bind_mask,
                        args_start,
                        out_start,
                        args_len,
                    );
                }
            }
            res
        }
    }
}

    pub fn subst_bvar(
        &mut self,
        body_id: u32,
        arg_id: u32,
        depth: u32,
        rec_depth: usize,
    ) -> (res: Option<u32>)
        requires
            spec_pool_wf(old(self)),
            (body_id as int) < old(self).nodes@.len(),
            (arg_id as int) < old(self).nodes@.len(),
            rec_depth <= MAX_TERM_DEPTH,
        ensures
            spec_pool_wf(final(self)),
            spec_pool_extends(old(self), final(self)),
            match res {
                Some(out_id) => (out_id as int) < final(self).nodes@.len()
                    && spec_is_subst_bvar(final(self), body_id, arg_id, depth, out_id),
                None => true,
            },
        decreases MAX_TERM_DEPTH - rec_depth,
    {
        let bn = self.nodes[body_id as usize];
        match bn {
            TermNode::ConstI64 { .. }
            | TermNode::ConstSym { .. }
            | TermNode::Meta { .. }
            | TermNode::Ref { .. }
            | TermNode::CycleRef { .. } => {
                assert(spec_node_wf(self.nodes@, self.args@, self.hashes@, body_id as int));
                self.push_leaf(bn)
            }
            TermNode::BVar { idx } => {
                if idx == depth {
                    self.shift_bvar(arg_id, depth, 0, 0)
                } else if idx < depth {
                    self.push_leaf(TermNode::BVar { idx })
                } else {
                    self.push_leaf(TermNode::BVar { idx: idx - 1 })
                }
            }
            TermNode::Op { dialect, op, bind_mask, args_start, args_len } => {
                if rec_depth >= MAX_TERM_DEPTH {
                    return None;
                }
                proof {
                    lemma_op_wf(self, body_id);
                }
                let mut new_children: Vec<u32> = Vec::with_capacity(args_len as usize);
                let mut k: u32 = 0;
                while k < args_len
                    invariant
                        0 <= k <= args_len,
                        spec_pool_wf(self),
                        spec_pool_extends(old(self), self),
                        (body_id as int) < old(self).nodes@.len(),
                        (arg_id as int) < old(self).nodes@.len(),
                        old(self).nodes@[body_id as int] == (TermNode::Op {
                            dialect,
                            op,
                            bind_mask,
                            args_start,
                            args_len,
                        }),
                        self.nodes@[body_id as int] == bn,
                        (args_start as int) + (args_len as int) <= old(self).args@.len(),
                        new_children@.len() == k as int,
                        rec_depth < MAX_TERM_DEPTH,
                        forall |j: int| 0 <= j && j < (k as int) ==>
                            (#[trigger] new_children@[j] as int) < self.nodes@.len(),
                        forall |j: int| 0 <= j && j < (k as int) && #[trigger] spec_child_is_bound(bind_mask, j) ==>
                            depth < u32::MAX,
                        forall |j: int| 0 <= j && j < (k as int) ==>
                            (spec_arg(old(self), args_start, j) as int) < (body_id as int)
                            && spec_is_subst_bvar(
                                self,
                                #[trigger] spec_arg(old(self), args_start, j),
                                arg_id,
                                spec_next_depth(bind_mask, j, depth),
                                new_children@[j],
                            ),
                    decreases args_len - k,
                {
                    let is_bnd = child_is_bound(bind_mask, k);
                    let next_d = if is_bnd {
                        if depth == u32::MAX {
                            return None;
                        }
                        depth + 1
                    } else {
                        depth
                    };
                    let c_src = self.args[(args_start as usize) + (k as usize)];
                    let ghost snap_pool = *self;
                    proof {
                        lemma_op_child_lt(old(self), body_id, args_start, args_len, k as int);
                        assert(c_src == spec_arg(old(self), args_start, k as int));
                        assert(next_d == spec_next_depth(bind_mask, k as int, depth));
                    }
                    let c_out = match self.subst_bvar(c_src, arg_id, next_d, rec_depth + 1) {
                        Some(id) => id,
                        None => return None,
                    };
                    proof {
                        assert forall |j: int| 0 <= j && j < (k as int) implies
                            (#[trigger] new_children@[j] as int) < self.nodes@.len()
                            && spec_is_subst_bvar(
                                self,
                                spec_arg(old(self), args_start, j),
                                arg_id,
                                spec_next_depth(bind_mask, j, depth),
                                new_children@[j],
                            ) by {
                            let nd = spec_next_depth(bind_mask, j, depth);
                            let old_c = spec_arg(old(self), args_start, j);
                            assert(old_c == spec_arg(&snap_pool, args_start, j)) by {
                                reveal(spec_arg);
                            };
                            assert((new_children@[j] as int) < snap_pool.nodes@.len());
                            lemma_is_subst_bvar_extend(
                                &snap_pool,
                                self,
                                old_c,
                                arg_id,
                                nd,
                                new_children@[j],
                            );
                        };
                    }
                    new_children.push(c_out);
                    proof {
                        assert forall |j: int| 0 <= j && j < ((k + 1) as int) && #[trigger] spec_child_is_bound(bind_mask, j) implies
                            depth < u32::MAX by {};
                        assert forall |j: int| 0 <= j && j < ((k + 1) as int) implies
                            (#[trigger] new_children@[j] as int) < self.nodes@.len()
                            && (spec_arg(old(self), args_start, j) as int) < (body_id as int)
                            && spec_is_subst_bvar(
                                self,
                                #[trigger] spec_arg(old(self), args_start, j),
                                arg_id,
                                spec_next_depth(bind_mask, j, depth),
                                new_children@[j],
                            ) by {
                            if j < (k as int) {
                                let _x = spec_arg(old(self), args_start, j);
                                let _y = new_children@[j];
                            } else {
                                assert(j == k as int);
                                assert(new_children@[k as int] == c_out);
                            }
                        };
                    }
                    k += 1;
                }
                let ghost before_op = *self;
                let children_slice = new_children.as_slice();
                let res = self.push_op(dialect, op, bind_mask, children_slice);
                proof {
                    if let Some(oid) = res {
                        let ghost out_start = before_op.args@.len() as u32;
                        assert forall |j: int| 0 <= j && j < (args_len as int) && #[trigger] spec_child_is_bound(bind_mask, j) implies
                            depth < u32::MAX by {};
                        assert forall |j: int| 0 <= j && j < (args_len as int) implies
                            (spec_arg(self, args_start, j) as int) < (body_id as int)
                            && spec_is_subst_bvar(
                                self,
                                #[trigger] spec_arg(self, args_start, j),
                                arg_id,
                                spec_next_depth(bind_mask, j, depth),
                                spec_arg(self, out_start, j),
                            ) by {
                            let nd = spec_next_depth(bind_mask, j, depth);
                            let old_c = spec_arg(old(self), args_start, j);
                            assert(old_c == spec_arg(&before_op, args_start, j)) by {
                                reveal(spec_arg);
                            };
                            assert(old_c == spec_arg(self, args_start, j)) by {
                                reveal(spec_arg);
                            };
                            assert(spec_arg(self, out_start, j) == self.args@[(before_op.args@.len() as int) + j]) by {
                                reveal(spec_arg);
                            };
                            assert(spec_arg(self, out_start, j) == new_children@[j]);
                            assert((new_children@[j] as int) < before_op.nodes@.len());
                            assert((old_c as int) < (body_id as int));
                            lemma_is_subst_bvar_extend(
                                &before_op,
                                self,
                                old_c,
                                arg_id,
                                nd,
                                new_children@[j],
                            );
                        };
                        lemma_is_subst_bvar_op(
                            self,
                            body_id,
                            arg_id,
                            depth,
                            oid,
                            dialect,
                            op,
                            bind_mask,
                            args_start,
                            out_start,
                            args_len,
                        );
                    }
                }
                res
            }
        }
    }
}

pub open spec fn spec_pool_extends(p_old: &TermPool, p_new: &TermPool) -> bool {
    spec_pool_wf(p_old) && spec_pool_wf(p_new)
        && p_old.nodes@.len() <= p_new.nodes@.len()
        && p_old.args@.len() <= p_new.args@.len()
        && p_old.hashes@.len() <= p_new.hashes@.len()
        && (forall |i: int| 0 <= i && i < p_old.nodes@.len() ==> p_new.nodes@[i] == p_old.nodes@[i])
        && (forall |j: int| 0 <= j && j < p_old.args@.len() ==> p_new.args@[j] == p_old.args@[j])
        && (forall |h: int| 0 <= h && h < p_old.hashes@.len() ==> p_new.hashes@[h] == p_old.hashes@[h])
}

pub proof fn lemma_is_shifted_extend(
    p_old: &TermPool,
    p_new: &TermPool,
    src_id: u32,
    delta: u32,
    cutoff: u32,
    out_id: u32,
)
    requires
        spec_pool_wf(p_old),
        spec_pool_wf(p_new),
        spec_pool_extends(p_old, p_new),
        (src_id as int) < p_old.nodes@.len(),
        (out_id as int) < p_old.nodes@.len(),
    ensures
        spec_is_shifted(p_new, src_id, delta, cutoff, out_id)
            == spec_is_shifted(p_old, src_id, delta, cutoff, out_id),
    decreases src_id,
{
    let n1 = p_old.nodes@[src_id as int];
    let n2 = p_old.nodes@[out_id as int];
    assert(p_new.nodes@[src_id as int] == n1);
    assert(p_new.nodes@[out_id as int] == n2);
    match (n1, n2) {
        (
            TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 },
            TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 },
        ) => {
            if d1 == d2 && o1 == o2 && b1 == b2 && l1 == l2 {
                assert forall |k: int| 0 <= k && k < (l1 as int) implies
                    spec_arg(p_new, s1, k) == spec_arg(p_old, s1, k)
                    && spec_arg(p_new, s2, k) == spec_arg(p_old, s2, k)
                    && (spec_arg(p_new, s1, k) as int) < (src_id as int)
                    && (spec_arg(p_old, s1, k) as int) < (src_id as int)
                by {
                    lemma_op_child_lt(p_old, src_id, s1, l1, k);
                    lemma_op_child_lt(p_old, out_id, s2, l2, k);
                    reveal(spec_arg);
                };
                assert forall |k: int| 0 <= k && k < (l1 as int) implies
                    spec_is_shifted(
                        p_new,
                        #[trigger] spec_arg(p_new, s1, k),
                        delta,
                        spec_next_depth(b1, k, cutoff),
                        spec_arg(p_new, s2, k),
                    ) == spec_is_shifted(
                        p_old,
                        spec_arg(p_old, s1, k),
                        delta,
                        spec_next_depth(b1, k, cutoff),
                        spec_arg(p_old, s2, k),
                    )
                by {
                    lemma_op_child_lt(p_old, src_id, s1, l1, k);
                    lemma_op_child_lt(p_old, out_id, s2, l2, k);
                    lemma_is_shifted_extend(p_old, p_new, spec_arg(p_old, s1, k), delta, spec_next_depth(b1, k, cutoff), spec_arg(p_old, s2, k));
                };
                assert forall |k: int| 0 <= k && k < (l1 as int) implies
                    spec_is_shifted(
                        p_new,
                        spec_arg(p_new, s1, k),
                        delta,
                        spec_next_depth(b1, k, cutoff),
                        spec_arg(p_new, s2, k),
                    ) == spec_is_shifted(
                        p_old,
                        #[trigger] spec_arg(p_old, s1, k),
                        delta,
                        spec_next_depth(b1, k, cutoff),
                        spec_arg(p_old, s2, k),
                    )
                by {
                    lemma_op_child_lt(p_old, src_id, s1, l1, k);
                    lemma_op_child_lt(p_old, out_id, s2, l2, k);
                    lemma_is_shifted_extend(p_old, p_new, spec_arg(p_old, s1, k), delta, spec_next_depth(b1, k, cutoff), spec_arg(p_old, s2, k));
                };
            }
        }
        _ => {
            assert(spec_node_wf(p_old.nodes@, p_old.args@, p_old.hashes@, src_id as int));
            assert(spec_node_wf(p_old.nodes@, p_old.args@, p_old.hashes@, out_id as int));
            assert(spec_is_shifted(p_new, src_id, delta, cutoff, out_id)
                == spec_is_shifted(p_old, src_id, delta, cutoff, out_id));
        }
    }
}

pub proof fn lemma_is_subst_bvar_extend(
    p_old: &TermPool,
    p_new: &TermPool,
    body_id: u32,
    arg_id: u32,
    depth: u32,
    out_id: u32,
)
    requires
        spec_pool_wf(p_old),
        spec_pool_wf(p_new),
        spec_pool_extends(p_old, p_new),
        (body_id as int) < p_old.nodes@.len(),
        (arg_id as int) < p_old.nodes@.len(),
        (out_id as int) < p_old.nodes@.len(),
    ensures
        spec_is_subst_bvar(p_new, body_id, arg_id, depth, out_id)
            == spec_is_subst_bvar(p_old, body_id, arg_id, depth, out_id),
    decreases body_id,
{
    let bn = p_old.nodes@[body_id as int];
    let on = p_old.nodes@[out_id as int];
    assert(p_new.nodes@[body_id as int] == bn);
    assert(p_new.nodes@[out_id as int] == on);
    match bn {
        TermNode::BVar { idx } => {
            if idx == depth {
                lemma_is_shifted_extend(p_old, p_new, arg_id, depth, 0, out_id);
            }
        }
        TermNode::Op { dialect: d1, op: o1, bind_mask: b1, args_start: s1, args_len: l1 } => {
            match on {
                TermNode::Op { dialect: d2, op: o2, bind_mask: b2, args_start: s2, args_len: l2 } => {
                    if d1 == d2 && o1 == o2 && b1 == b2 && l1 == l2 {
                        assert forall |k: int| 0 <= k && k < (l1 as int) implies
                            spec_arg(p_new, s1, k) == spec_arg(p_old, s1, k)
                            && spec_arg(p_new, s2, k) == spec_arg(p_old, s2, k)
                            && (spec_arg(p_new, s1, k) as int) < (body_id as int)
                            && (spec_arg(p_old, s1, k) as int) < (body_id as int)
                        by {
                            lemma_op_child_lt(p_old, body_id, s1, l1, k);
                            lemma_op_child_lt(p_old, out_id, s2, l2, k);
                            reveal(spec_arg);
                        };
                        assert forall |k: int| 0 <= k && k < (l1 as int) implies
                            spec_is_subst_bvar(
                                p_new,
                                #[trigger] spec_arg(p_new, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_new, s2, k),
                            ) == spec_is_subst_bvar(
                                p_old,
                                spec_arg(p_old, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_old, s2, k),
                            )
                        by {
                            lemma_op_child_lt(p_old, body_id, s1, l1, k);
                            lemma_op_child_lt(p_old, out_id, s2, l2, k);
                            lemma_is_subst_bvar_extend(
                                p_old,
                                p_new,
                                spec_arg(p_old, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_old, s2, k),
                            );
                        };
                        assert forall |k: int| 0 <= k && k < (l1 as int) implies
                            spec_is_subst_bvar(
                                p_new,
                                spec_arg(p_new, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_new, s2, k),
                            ) == spec_is_subst_bvar(
                                p_old,
                                #[trigger] spec_arg(p_old, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_old, s2, k),
                            )
                        by {
                            lemma_op_child_lt(p_old, body_id, s1, l1, k);
                            lemma_op_child_lt(p_old, out_id, s2, l2, k);
                            lemma_is_subst_bvar_extend(
                                p_old,
                                p_new,
                                spec_arg(p_old, s1, k),
                                arg_id,
                                spec_next_depth(b1, k, depth),
                                spec_arg(p_old, s2, k),
                            );
                        };
                    }
                }
                _ => {
                    assert(spec_is_subst_bvar(p_new, body_id, arg_id, depth, out_id)
                        == spec_is_subst_bvar(p_old, body_id, arg_id, depth, out_id));
                }
            }
        }
        _ => {
            assert(spec_node_wf(p_old.nodes@, p_old.args@, p_old.hashes@, body_id as int));
            assert(spec_node_wf(p_old.nodes@, p_old.args@, p_old.hashes@, out_id as int));
            assert(spec_is_subst_bvar(p_new, body_id, arg_id, depth, out_id)
                == spec_is_subst_bvar(p_old, body_id, arg_id, depth, out_id));
        }
    }
}

} // verus!
