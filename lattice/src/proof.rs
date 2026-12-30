use vstd::prelude::*;
use crate::cap::{PERM_READ, PERM_SCRUB, PERM_WRITE};
use crate::term::{is_subst_bvar, matches_inst, terms_struct_eq, TermNode, TermPool};
#[cfg(verus_keep_ghost)]
use crate::term::{
    lemma_op_child_lt, lemma_op_wf, spec_arg, spec_env_wf, spec_is_subst_bvar, spec_matches_inst,
    spec_pool_wf, spec_terms_struct_eq,
};

verus! {

pub const DIALECT_CORE: u32 = 1;
pub const OP_CORE_LAM: u32 = 1;
pub const OP_CORE_APP: u32 = 2;
pub const OP_CORE_LET: u32 = 3;
pub const OP_CORE_PAIR: u32 = 4;
pub const OP_CORE_FST: u32 = 5;
pub const OP_CORE_SND: u32 = 6;

pub const DIALECT_ARITH: u32 = 2;
pub const OP_ARITH_ADD: u32 = 1;
pub const OP_ARITH_SUB: u32 = 2;
pub const OP_ARITH_MUL: u32 = 3;
pub const OP_ARITH_NEG: u32 = 4;
pub const OP_ARITH_EQ: u32 = 5;
pub const OP_ARITH_LT: u32 = 6;

pub const DIALECT_TREE: u32 = 3;
pub const OP_TREE_LEAF: u32 = 1;
pub const OP_TREE_APP: u32 = 2;

pub const DIALECT_SSA: u32 = 4;
pub const OP_SSA_ADD: u32 = 1;
pub const OP_SSA_SUB: u32 = 2;
pub const OP_SSA_MUL: u32 = 3;
pub const OP_SSA_NEG: u32 = 4;
pub const OP_SSA_LET: u32 = 5;
pub const OP_SSA_RET: u32 = 6;

pub const DIALECT_CAP: u32 = 5;
pub const OP_CAP_PTR: u32 = 1;
pub const OP_CAP_ATTEN: u32 = 2;
pub const OP_CAP_LOAD: u32 = 3;
pub const OP_CAP_STORE: u32 = 4;
pub const OP_CAP_SCRUB: u32 = 5;
pub const OP_CAP_ALLOC: u32 = 6;
pub const OP_CAP_FOT_DEREF: u32 = 7;

pub const DIALECT_TRIAGE: u32 = 6;
pub const OP_TRIAGE_LEAF: u32 = 1;
pub const OP_TRIAGE_APP: u32 = 2;

pub const MAX_PROOF_STEPS: usize = 1_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AxiomRule {
    pub lhs: u32,
    pub rhs: u32,
}

pub struct RuleBook {
    pub pats: TermPool,
    pub rules: Vec<AxiomRule>,
}

pub open spec fn spec_rulebook_wf(rb: &RuleBook) -> bool {
    spec_pool_wf(&rb.pats)
        && (forall |i: int| 0 <= i && i < rb.rules@.len() ==>
            (#[trigger] rb.rules@[i].lhs as int) < rb.pats.nodes@.len()
            && (rb.rules@[i].rhs as int) < rb.pats.nodes@.len())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofStep {
    Refl { term: u32 },
    Symm { sub: u32 },
    Trans { left: u32, right: u32 },
    Cong {
        dialect: u32,
        op: u32,
        bind_mask: u32,
        steps_start: u32,
        steps_len: u32,
        lhs_op: u32,
        rhs_op: u32,
    },
    AxiomInst {
        rule_id: u32,
        env_start: u32,
        env_len: u32,
        lhs_id: u32,
        rhs_id: u32,
    },
    BetaReduce {
        lam_app: u32,
        out_id: u32,
    },
    ConstFold {
        lhs_id: u32,
        rhs_id: u32,
    },
    TreeReduce {
        lhs_id: u32,
        rhs_id: u32,
    },
    CapReduce {
        lhs_id: u32,
        rhs_id: u32,
    },
    TriageReduce {
        lhs_id: u32,
        rhs_id: u32,
    },
}

#[derive(Clone, Debug)]
pub struct ProofPool {
    pub steps: Vec<ProofStep>,
    pub sub_steps: Vec<u32>,
    pub env_args: Vec<(u32, u32)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofError {
    OutOfBounds,
    TooManySteps,
    CycleOrOrderViolation,
    StructMismatch,
    CongMismatch,
    AxiomMismatch,
    BetaMismatch,
    ConstFoldMismatch,
    TreeReduceMismatch,
    CapReduceMismatch,
    TriageReduceMismatch,
}

pub open spec fn spec_is_op3(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> Option<(u32, u32, u32)> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
                if d == dialect && o == op && b == bind_mask && l == 3
                    && (s as int) + 3 <= pool.args@.len()
                {
                    Some((spec_arg(pool, s, 0), spec_arg(pool, s, 1), spec_arg(pool, s, 2)))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub open spec fn spec_is_op4(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> Option<(u32, u32, u32, u32)> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
                if d == dialect && o == op && b == bind_mask && l == 4
                    && (s as int) + 4 <= pool.args@.len()
                {
                    Some((
                        spec_arg(pool, s, 0),
                        spec_arg(pool, s, 1),
                        spec_arg(pool, s, 2),
                        spec_arg(pool, s, 3),
                    ))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub open spec fn spec_is_op5(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> Option<(u32, u32, u32, u32, u32)> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
                if d == dialect && o == op && b == bind_mask && l == 5
                    && (s as int) + 5 <= pool.args@.len()
                {
                    Some((
                        spec_arg(pool, s, 0),
                        spec_arg(pool, s, 1),
                        spec_arg(pool, s, 2),
                        spec_arg(pool, s, 3),
                        spec_arg(pool, s, 4),
                    ))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub fn as_op3(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: Option<(u32, u32, u32)>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op3(pool, id, dialect, op, bind_mask),
        match res {
            Some((a, b, c)) => (a as int) < (id as int) && (b as int) < (id as int) && (c as int) < (id as int),
            None => true,
        },
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
            if d == dialect && o == op && b == bind_mask && l == 3 {
                proof {
                    lemma_op_child_lt(pool, id, s, l, 0);
                    lemma_op_child_lt(pool, id, s, l, 1);
                    lemma_op_child_lt(pool, id, s, l, 2);
                }
                let a = pool.args[s as usize];
                let b_arg = pool.args[(s as usize) + 1];
                let c = pool.args[(s as usize) + 2];
                Some((a, b_arg, c))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn as_op4(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: Option<(u32, u32, u32, u32)>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op4(pool, id, dialect, op, bind_mask),
        match res {
            Some((a, b, c, d)) =>
                (a as int) < (id as int)
                && (b as int) < (id as int)
                && (c as int) < (id as int)
                && (d as int) < (id as int),
            None => true,
        },
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
            if d == dialect && o == op && b == bind_mask && l == 4 {
                proof {
                    lemma_op_child_lt(pool, id, s, l, 0);
                    lemma_op_child_lt(pool, id, s, l, 1);
                    lemma_op_child_lt(pool, id, s, l, 2);
                    lemma_op_child_lt(pool, id, s, l, 3);
                }
                let a = pool.args[s as usize];
                let b_arg = pool.args[(s as usize) + 1];
                let c = pool.args[(s as usize) + 2];
                let d_arg = pool.args[(s as usize) + 3];
                Some((a, b_arg, c, d_arg))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn as_op5(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: Option<(u32, u32, u32, u32, u32)>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op5(pool, id, dialect, op, bind_mask),
        match res {
            Some((a, b, c, d, e)) =>
                (a as int) < (id as int)
                && (b as int) < (id as int)
                && (c as int) < (id as int)
                && (d as int) < (id as int)
                && (e as int) < (id as int),
            None => true,
        },
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
            if d == dialect && o == op && b == bind_mask && l == 5 {
                proof {
                    lemma_op_child_lt(pool, id, s, l, 0);
                    lemma_op_child_lt(pool, id, s, l, 1);
                    lemma_op_child_lt(pool, id, s, l, 2);
                    lemma_op_child_lt(pool, id, s, l, 3);
                    lemma_op_child_lt(pool, id, s, l, 4);
                }
                let a = pool.args[s as usize];
                let b_arg = pool.args[(s as usize) + 1];
                let c = pool.args[(s as usize) + 2];
                let d_arg = pool.args[(s as usize) + 3];
                let e = pool.args[(s as usize) + 4];
                Some((a, b_arg, c, d_arg, e))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub open spec fn spec_is_op2(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> Option<(u32, u32)> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
                if d == dialect && o == op && b == bind_mask && l == 2
                    && (s as int) + 2 <= pool.args@.len()
                {
                    Some((spec_arg(pool, s, 0), spec_arg(pool, s, 1)))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub open spec fn spec_is_op1(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> Option<u32> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
                if d == dialect && o == op && b == bind_mask && l == 1
                    && (s as int) + 1 <= pool.args@.len()
                {
                    Some(spec_arg(pool, s, 0))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub open spec fn spec_is_op0(
    pool: &TermPool,
    id: u32,
    dialect: u32,
    op: u32,
    bind_mask: u32,
) -> bool {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        false
    } else {
        match pool.nodes@[id as int] {
            TermNode::Op { dialect: d, op: o, bind_mask: b, args_len: l, .. } => {
                d == dialect && o == op && b == bind_mask && l == 0
            }
            _ => false,
        }
    }
}

pub fn as_op2(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: Option<(u32, u32)>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op2(pool, id, dialect, op, bind_mask),
        match res {
            Some((a, b)) => (a as int) < (id as int) && (b as int) < (id as int),
            None => true,
        },
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
            if d == dialect && o == op && b == bind_mask && l == 2 {
                proof {
                    lemma_op_child_lt(pool, id, s, l, 0);
                    lemma_op_child_lt(pool, id, s, l, 1);
                }
                let a = pool.args[s as usize];
                let c = pool.args[(s as usize) + 1];
                Some((a, c))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn as_op1(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: Option<u32>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op1(pool, id, dialect, op, bind_mask),
        match res {
            Some(a) => (a as int) < (id as int),
            None => true,
        },
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_start: s, args_len: l } => {
            if d == dialect && o == op && b == bind_mask && l == 1 {
                proof {
                    lemma_op_child_lt(pool, id, s, l, 0);
                }
                let a = pool.args[s as usize];
                Some(a)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn is_op0(pool: &TermPool, id: u32, dialect: u32, op: u32, bind_mask: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_is_op0(pool, id, dialect, op, bind_mask),
{
    match pool.nodes[id as usize] {
        TermNode::Op { dialect: d, op: o, bind_mask: b, args_len: l, .. } => {
            d == dialect && o == op && b == bind_mask && l == 0
        }
        _ => false,
    }
}

pub open spec fn spec_beta_valid(pool: &TermPool, lam_app: u32, out_id: u32) -> bool {
    if !(spec_pool_wf(pool)
        && (lam_app as int) < pool.nodes@.len()
        && (out_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match spec_is_op2(pool, lam_app, DIALECT_CORE, OP_CORE_APP, 0) {
            Some((lam_id, arg_id)) => {
                if !((lam_id as int) < pool.nodes@.len() && (arg_id as int) < pool.nodes@.len()) {
                    false
                } else {
                    match spec_is_op1(pool, lam_id, DIALECT_CORE, OP_CORE_LAM, 1) {
                        Some(body_id) => {
                            (body_id as int) < pool.nodes@.len()
                                && spec_is_subst_bvar(pool, body_id, arg_id, 0, out_id)
                        }
                        None => false,
                    }
                }
            }
            None => match spec_is_op2(pool, lam_app, DIALECT_CORE, OP_CORE_LET, 2) {
                Some((arg_id, body_id)) => {
                    (arg_id as int) < pool.nodes@.len()
                        && (body_id as int) < pool.nodes@.len()
                        && spec_is_subst_bvar(pool, body_id, arg_id, 0, out_id)
                }
                None => match spec_is_op2(pool, lam_app, DIALECT_SSA, OP_SSA_LET, 2) {
                    Some((arg_id, body_id)) => {
                        (arg_id as int) < pool.nodes@.len()
                            && (body_id as int) < pool.nodes@.len()
                            && spec_is_subst_bvar(pool, body_id, arg_id, 0, out_id)
                    }
                    None => false,
                },
            },
        }
    }
}

pub fn check_beta_reduce(pool: &TermPool, lam_app: u32, out_id: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (lam_app as int) < pool.nodes@.len(),
        (out_id as int) < pool.nodes@.len(),
    ensures
        res == spec_beta_valid(pool, lam_app, out_id),
{
    if let Some(app_children) = as_op2(pool, lam_app, DIALECT_CORE, OP_CORE_APP, 0) {
        let lam_id = app_children.0;
        let arg_id = app_children.1;
        let body_id = match as_op1(pool, lam_id, DIALECT_CORE, OP_CORE_LAM, 1) {
            Some(b) => b,
            None => return false,
        };
        is_subst_bvar(pool, body_id, arg_id, 0, out_id)
    } else if let Some((arg_id, body_id)) = as_op2(pool, lam_app, DIALECT_CORE, OP_CORE_LET, 2) {
        is_subst_bvar(pool, body_id, arg_id, 0, out_id)
    } else if let Some((arg_id, body_id)) = as_op2(pool, lam_app, DIALECT_SSA, OP_SSA_LET, 2) {
        is_subst_bvar(pool, body_id, arg_id, 0, out_id)
    } else {
        false
    }
}

pub open spec fn spec_const_fold_valid(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> bool {
    if !(spec_pool_wf(pool)
        && (lhs_id as int) < pool.nodes@.len()
        && (rhs_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match pool.nodes@[rhs_id as int] {
            TermNode::ConstI64 { val: rv } => {
                match pool.nodes@[lhs_id as int] {
                    TermNode::Op { dialect, op, bind_mask, args_start, args_len } => {
                        if dialect != DIALECT_ARITH || bind_mask != 0 {
                            false
                        } else if op == OP_ARITH_NEG && args_len == 1
                            && (args_start as int) + 1 <= pool.args@.len()
                        {
                            let a_id = spec_arg(pool, args_start, 0);
                            if !((a_id as int) < pool.nodes@.len()) {
                                false
                            } else {
                                match pool.nodes@[a_id as int] {
                                    TermNode::ConstI64 { val: av } => {
                                        (av as int) > i64::MIN as int && rv == -av
                                    }
                                    _ => false,
                                }
                            }
                        } else if args_len == 2 && (args_start as int) + 2 <= pool.args@.len() {
                            let a_id = spec_arg(pool, args_start, 0);
                            let b_id = spec_arg(pool, args_start, 1);
                            if !((a_id as int) < pool.nodes@.len() && (b_id as int) < pool.nodes@.len()) {
                                false
                            } else {
                                match (pool.nodes@[a_id as int], pool.nodes@[b_id as int]) {
                                    (TermNode::ConstI64 { val: av }, TermNode::ConstI64 { val: bv }) => {
                                        if op == OP_ARITH_ADD {
                                            (av as int) + (bv as int) >= i64::MIN as int
                                                && (av as int) + (bv as int) <= i64::MAX as int
                                                && rv == av + bv
                                        } else if op == OP_ARITH_SUB {
                                            (av as int) - (bv as int) >= i64::MIN as int
                                                && (av as int) - (bv as int) <= i64::MAX as int
                                                && rv == av - bv
                                        } else if op == OP_ARITH_MUL {
                                            (av as int) * (bv as int) >= i64::MIN as int
                                                && (av as int) * (bv as int) <= i64::MAX as int
                                                && rv == av * bv
                                        } else if op == OP_ARITH_EQ {
                                            rv == (if av == bv { 1i64 } else { 0i64 })
                                        } else if op == OP_ARITH_LT {
                                            rv == (if av < bv { 1i64 } else { 0i64 })
                                        } else {
                                            false
                                        }
                                    }
                                    _ => false,
                                }
                            }
                        } else {
                            false
                        }
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

pub fn check_const_fold(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (lhs_id as int) < pool.nodes@.len(),
        (rhs_id as int) < pool.nodes@.len(),
    ensures
        res == spec_const_fold_valid(pool, lhs_id, rhs_id),
{
    let rv = match pool.nodes[rhs_id as usize] {
        TermNode::ConstI64 { val } => val,
        _ => return false,
    };
    let (dialect, op, bind_mask, args_start, args_len) = match pool.nodes[lhs_id as usize] {
        TermNode::Op { dialect, op, bind_mask, args_start, args_len } => {
            (dialect, op, bind_mask, args_start, args_len)
        }
        _ => return false,
    };
    if dialect != DIALECT_ARITH || bind_mask != 0 {
        return false;
    }
    if op == OP_ARITH_NEG && args_len == 1 {
        proof {
            lemma_op_child_lt(pool, lhs_id, args_start, args_len, 0);
        }
        let a_id = pool.args[args_start as usize];
        match pool.nodes[a_id as usize] {
            TermNode::ConstI64 { val: av } => {
                if av == i64::MIN {
                    false
                } else {
                    rv == -av
                }
            }
            _ => false,
        }
    } else if args_len == 2 {
        proof {
            lemma_op_child_lt(pool, lhs_id, args_start, args_len, 0);
            lemma_op_child_lt(pool, lhs_id, args_start, args_len, 1);
        }
        let a_id = pool.args[args_start as usize];
        let b_id = pool.args[(args_start as usize) + 1];
        match (pool.nodes[a_id as usize], pool.nodes[b_id as usize]) {
            (TermNode::ConstI64 { val: av }, TermNode::ConstI64 { val: bv }) => {
                if op == OP_ARITH_ADD {
                    match av.checked_add(bv) {
                        Some(sum) => rv == sum,
                        None => false,
                    }
                } else if op == OP_ARITH_SUB {
                    match av.checked_sub(bv) {
                        Some(diff) => rv == diff,
                        None => false,
                    }
                } else if op == OP_ARITH_MUL {
                    match av.checked_mul(bv) {
                        Some(prod) => rv == prod,
                        None => false,
                    }
                } else if op == OP_ARITH_EQ {
                    rv == (if av == bv { 1i64 } else { 0i64 })
                } else if op == OP_ARITH_LT {
                    rv == (if av < bv { 1i64 } else { 0i64 })
                } else {
                    false
                }
            }
            _ => false,
        }
    } else {
        false
    }
}

/// Barry Jay's Tree Calculus (Δ) single-step reduction specification:
///   1. Δ Δ y z           ≡ y
///   2. Δ (Δ x) y z       ≡ (y z) (x z)
///   3. Δ (Δ w x) y z     ≡ (z w) x
pub open spec fn spec_tree_reduce_valid(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> bool {
    if !(spec_pool_wf(pool)
        && (lhs_id as int) < pool.nodes@.len()
        && (rhs_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match spec_is_op2(pool, lhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
            Some((f2, z)) => {
                if !((f2 as int) < pool.nodes@.len() && (z as int) < pool.nodes@.len()) {
                    false
                } else {
                    match spec_is_op2(pool, f2, DIALECT_TREE, OP_TREE_APP, 0) {
                        Some((f1, y)) => {
                            if !((f1 as int) < pool.nodes@.len() && (y as int) < pool.nodes@.len()) {
                                false
                            } else {
                                match spec_is_op2(pool, f1, DIALECT_TREE, OP_TREE_APP, 0) {
                                    Some((leaf, a)) => {
                                        if !((leaf as int) < pool.nodes@.len()
                                            && (a as int) < pool.nodes@.len()
                                            && spec_is_op0(pool, leaf, DIALECT_TREE, OP_TREE_LEAF, 0))
                                        {
                                            false
                                        } else if spec_is_op0(pool, a, DIALECT_TREE, OP_TREE_LEAF, 0) {
                                            // Rule 1: ((Δ Δ) y) z ≡ y
                                            spec_terms_struct_eq(pool, rhs_id, pool, y)
                                        } else {
                                            match spec_is_op2(pool, a, DIALECT_TREE, OP_TREE_APP, 0) {
                                                Some((a_left, x)) => {
                                                    if !((a_left as int) < pool.nodes@.len()
                                                        && (x as int) < pool.nodes@.len())
                                                    {
                                                        false
                                                    } else if spec_is_op0(pool, a_left, DIALECT_TREE, OP_TREE_LEAF, 0) {
                                                        // Rule 2: ((Δ (Δ x)) y) z ≡ (y z) (x z)
                                                        match spec_is_op2(pool, rhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
                                                            Some((r_left, r_right)) => {
                                                                if !((r_left as int) < pool.nodes@.len()
                                                                    && (r_right as int) < pool.nodes@.len())
                                                                {
                                                                    false
                                                                } else {
                                                                    match (
                                                                        spec_is_op2(pool, r_left, DIALECT_TREE, OP_TREE_APP, 0),
                                                                        spec_is_op2(pool, r_right, DIALECT_TREE, OP_TREE_APP, 0),
                                                                    ) {
                                                                        (Some((ry, rz1)), Some((rx, rz2))) => {
                                                                            (ry as int) < pool.nodes@.len()
                                                                                && (rz1 as int) < pool.nodes@.len()
                                                                                && (rx as int) < pool.nodes@.len()
                                                                                && (rz2 as int) < pool.nodes@.len()
                                                                                && spec_terms_struct_eq(pool, ry, pool, y)
                                                                                && spec_terms_struct_eq(pool, rz1, pool, z)
                                                                                && spec_terms_struct_eq(pool, rx, pool, x)
                                                                                && spec_terms_struct_eq(pool, rz2, pool, z)
                                                                        }
                                                                        _ => false,
                                                                    }
                                                                }
                                                            }
                                                            None => false,
                                                        }
                                                    } else {
                                                        // Rule 3: ((Δ ((Δ w) x)) y) z ≡ (z w) x
                                                        match spec_is_op2(pool, a_left, DIALECT_TREE, OP_TREE_APP, 0) {
                                                            Some((a_leaf, w)) => {
                                                                if !((a_leaf as int) < pool.nodes@.len()
                                                                    && (w as int) < pool.nodes@.len()
                                                                    && spec_is_op0(pool, a_leaf, DIALECT_TREE, OP_TREE_LEAF, 0))
                                                                {
                                                                    false
                                                                } else {
                                                                    match spec_is_op2(pool, rhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
                                                                        Some((r_left, rx)) => {
                                                                            if !((r_left as int) < pool.nodes@.len()
                                                                                && (rx as int) < pool.nodes@.len())
                                                                            {
                                                                                false
                                                                            } else {
                                                                                match spec_is_op2(pool, r_left, DIALECT_TREE, OP_TREE_APP, 0) {
                                                                                    Some((rz, rw)) => {
                                                                                        (rz as int) < pool.nodes@.len()
                                                                                            && (rw as int) < pool.nodes@.len()
                                                                                            && spec_terms_struct_eq(pool, rz, pool, z)
                                                                                            && spec_terms_struct_eq(pool, rw, pool, w)
                                                                                            && spec_terms_struct_eq(pool, rx, pool, x)
                                                                                    }
                                                                                    None => false,
                                                                                }
                                                                            }
                                                                        }
                                                                        None => false,
                                                                    }
                                                                }
                                                            }
                                                            None => false,
                                                        }
                                                    }
                                                }
                                                None => false,
                                            }
                                        }
                                    }
                                    None => false,
                                }
                            }
                        }
                        None => false,
                    }
                }
            }
            None => false,
        }
    }
}

pub fn check_tree_reduce(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (lhs_id as int) < pool.nodes@.len(),
        (rhs_id as int) < pool.nodes@.len(),
    ensures
        res == spec_tree_reduce_valid(pool, lhs_id, rhs_id),
{
    let (f2, z) = match as_op2(pool, lhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    let (f1, y) = match as_op2(pool, f2, DIALECT_TREE, OP_TREE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    let (leaf, a) = match as_op2(pool, f1, DIALECT_TREE, OP_TREE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    if !is_op0(pool, leaf, DIALECT_TREE, OP_TREE_LEAF, 0) {
        return false;
    }
    if is_op0(pool, a, DIALECT_TREE, OP_TREE_LEAF, 0) {
        return terms_struct_eq(pool, rhs_id, pool, y);
    }
    let (a_left, x) = match as_op2(pool, a, DIALECT_TREE, OP_TREE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    if is_op0(pool, a_left, DIALECT_TREE, OP_TREE_LEAF, 0) {
        let (r_left, r_right) = match as_op2(pool, rhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        let (ry, rz1) = match as_op2(pool, r_left, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        let (rx, rz2) = match as_op2(pool, r_right, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        terms_struct_eq(pool, ry, pool, y)
            && terms_struct_eq(pool, rz1, pool, z)
            && terms_struct_eq(pool, rx, pool, x)
            && terms_struct_eq(pool, rz2, pool, z)
    } else {
        let (a_leaf, w) = match as_op2(pool, a_left, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        if !is_op0(pool, a_leaf, DIALECT_TREE, OP_TREE_LEAF, 0) {
            return false;
        }
        let (r_left, rx) = match as_op2(pool, rhs_id, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        let (rz, rw) = match as_op2(pool, r_left, DIALECT_TREE, OP_TREE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        terms_struct_eq(pool, rz, pool, z)
            && terms_struct_eq(pool, rw, pool, w)
            && terms_struct_eq(pool, rx, pool, x)
    }
}

/// 5-Rule Triage Calculus (Bader / Jay 2026) over `DIALECT_TRIAGE`:
/// 1. `((▽ ▽) y) z ≡ y`
/// 2. `((▽ (▽ x)) y) z ≡ (x z) (y z)`
/// 3a. `((▽ ((▽ w) x)) y) ▽ ≡ w`
/// 3b. `((▽ ((▽ w) x)) y) (▽ u) ≡ x u`
/// 3c. `((▽ ((▽ w) x)) y) ((▽ u) v) ≡ (y u) v`
pub open spec fn spec_triage_reduce_valid(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> bool {
    if !(spec_pool_wf(pool)
        && (lhs_id as int) < pool.nodes@.len()
        && (rhs_id as int) < pool.nodes@.len())
    {
        false
    } else {
        match spec_is_op2(pool, lhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some((f2, z)) => {
                if !((f2 as int) < pool.nodes@.len() && (z as int) < pool.nodes@.len()) {
                    false
                } else {
                    match spec_is_op2(pool, f2, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                        Some((f1, y)) => {
                            if !((f1 as int) < pool.nodes@.len() && (y as int) < pool.nodes@.len()) {
                                false
                            } else {
                                match spec_is_op2(pool, f1, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                    Some((leaf, a)) => {
                                        if !((leaf as int) < pool.nodes@.len()
                                            && (a as int) < pool.nodes@.len()
                                            && spec_is_op0(pool, leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0))
                                        {
                                            false
                                        } else if spec_is_op0(pool, a, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
                                            // Rule 1: ((▽ ▽) y) z ≡ y
                                            spec_terms_struct_eq(pool, rhs_id, pool, y)
                                        } else {
                                            match spec_is_op2(pool, a, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                Some((a_left, x)) => {
                                                    if !((a_left as int) < pool.nodes@.len()
                                                        && (x as int) < pool.nodes@.len())
                                                    {
                                                        false
                                                    } else if spec_is_op0(pool, a_left, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
                                                        // Rule 2: ((▽ (▽ x)) y) z ≡ (x z) (y z)
                                                        match spec_is_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                            Some((r_left, r_right)) => {
                                                                if !((r_left as int) < pool.nodes@.len()
                                                                    && (r_right as int) < pool.nodes@.len())
                                                                {
                                                                    false
                                                                } else {
                                                                    match (
                                                                        spec_is_op2(pool, r_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0),
                                                                        spec_is_op2(pool, r_right, DIALECT_TRIAGE, OP_TRIAGE_APP, 0),
                                                                    ) {
                                                                        (Some((rx, rz1)), Some((ry, rz2))) => {
                                                                            (rx as int) < pool.nodes@.len()
                                                                                && (rz1 as int) < pool.nodes@.len()
                                                                                && (ry as int) < pool.nodes@.len()
                                                                                && (rz2 as int) < pool.nodes@.len()
                                                                                && spec_terms_struct_eq(pool, rx, pool, x)
                                                                                && spec_terms_struct_eq(pool, rz1, pool, z)
                                                                                && spec_terms_struct_eq(pool, ry, pool, y)
                                                                                && spec_terms_struct_eq(pool, rz2, pool, z)
                                                                        }
                                                                        _ => false,
                                                                    }
                                                                }
                                                            }
                                                            None => false,
                                                        }
                                                    } else {
                                                        // a = ((▽ w) x)
                                                        match spec_is_op2(pool, a_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                            Some((a_leaf, w)) => {
                                                                if !((a_leaf as int) < pool.nodes@.len()
                                                                    && (w as int) < pool.nodes@.len()
                                                                    && spec_is_op0(pool, a_leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0))
                                                                {
                                                                    false
                                                                } else if spec_is_op0(pool, z, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
                                                                    // Rule 3a: ... ▽ ≡ w
                                                                    spec_terms_struct_eq(pool, rhs_id, pool, w)
                                                                } else {
                                                                    match spec_is_op2(pool, z, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                                        Some((z_left, z_arg)) => {
                                                                            if !((z_left as int) < pool.nodes@.len()
                                                                                && (z_arg as int) < pool.nodes@.len())
                                                                            {
                                                                                false
                                                                            } else if spec_is_op0(pool, z_left, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
                                                                                // Rule 3b: ... (▽ u) ≡ x u
                                                                                match spec_is_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                                                    Some((rx, ru)) => {
                                                                                        (rx as int) < pool.nodes@.len()
                                                                                            && (ru as int) < pool.nodes@.len()
                                                                                            && spec_terms_struct_eq(pool, rx, pool, x)
                                                                                            && spec_terms_struct_eq(pool, ru, pool, z_arg)
                                                                                    }
                                                                                    None => false,
                                                                                }
                                                                            } else {
                                                                                // Rule 3c: ... ((▽ u) v) ≡ (y u) v
                                                                                match spec_is_op2(pool, z_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                                                    Some((z_leaf, u)) => {
                                                                                        if !((z_leaf as int) < pool.nodes@.len()
                                                                                            && (u as int) < pool.nodes@.len()
                                                                                            && spec_is_op0(pool, z_leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0))
                                                                                        {
                                                                                            false
                                                                                        } else {
                                                                                            match spec_is_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                                                                Some((r_left, rv)) => {
                                                                                                    if !((r_left as int) < pool.nodes@.len()
                                                                                                        && (rv as int) < pool.nodes@.len())
                                                                                                    {
                                                                                                        false
                                                                                                    } else {
                                                                                                        match spec_is_op2(pool, r_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                                                                                                            Some((ry, ru)) => {
                                                                                                                (ry as int) < pool.nodes@.len()
                                                                                                                    && (ru as int) < pool.nodes@.len()
                                                                                                                    && spec_terms_struct_eq(pool, ry, pool, y)
                                                                                                                    && spec_terms_struct_eq(pool, ru, pool, u)
                                                                                                                    && spec_terms_struct_eq(pool, rv, pool, z_arg)
                                                                                                            }
                                                                                                            None => false,
                                                                                                        }
                                                                                                    }
                                                                                                }
                                                                                                None => false,
                                                                                            }
                                                                                        }
                                                                                    }
                                                                                    None => false,
                                                                                }
                                                                            }
                                                                        }
                                                                        None => false,
                                                                    }
                                                                }
                                                            }
                                                            None => false,
                                                        }
                                                    }
                                                }
                                                None => false,
                                            }
                                        }
                                    }
                                    None => false,
                                }
                            }
                        }
                        None => false,
                    }
                }
            }
            None => false,
        }
    }
}

pub fn check_triage_reduce(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (lhs_id as int) < pool.nodes@.len(),
        (rhs_id as int) < pool.nodes@.len(),
    ensures
        res == spec_triage_reduce_valid(pool, lhs_id, rhs_id),
{
    let (f2, z) = match as_op2(pool, lhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    let (f1, y) = match as_op2(pool, f2, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    let (leaf, a) = match as_op2(pool, f1, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    if !is_op0(pool, leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
        return false;
    }
    if is_op0(pool, a, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
        return terms_struct_eq(pool, rhs_id, pool, y);
    }
    let (a_left, x) = match as_op2(pool, a, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
        Some(p) => p,
        None => return false,
    };
    if is_op0(pool, a_left, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
        let (r_left, r_right) = match as_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        let (rx, rz1) = match as_op2(pool, r_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        let (ry, rz2) = match as_op2(pool, r_right, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        terms_struct_eq(pool, rx, pool, x)
            && terms_struct_eq(pool, rz1, pool, z)
            && terms_struct_eq(pool, ry, pool, y)
            && terms_struct_eq(pool, rz2, pool, z)
    } else {
        let (a_leaf, w) = match as_op2(pool, a_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        if !is_op0(pool, a_leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
            return false;
        }
        if is_op0(pool, z, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
            return terms_struct_eq(pool, rhs_id, pool, w);
        }
        let (z_left, z_arg) = match as_op2(pool, z, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
            Some(p) => p,
            None => return false,
        };
        if is_op0(pool, z_left, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
            let (rx, ru) = match as_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                Some(p) => p,
                None => return false,
            };
            terms_struct_eq(pool, rx, pool, x) && terms_struct_eq(pool, ru, pool, z_arg)
        } else {
            let (z_leaf, u) = match as_op2(pool, z_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                Some(p) => p,
                None => return false,
            };
            if !is_op0(pool, z_leaf, DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0) {
                return false;
            }
            let (r_left, rv) = match as_op2(pool, rhs_id, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                Some(p) => p,
                None => return false,
            };
            let (ry, ru) = match as_op2(pool, r_left, DIALECT_TRIAGE, OP_TRIAGE_APP, 0) {
                Some(p) => p,
                None => return false,
            };
            terms_struct_eq(pool, ry, pool, y)
                && terms_struct_eq(pool, ru, pool, u)
                && terms_struct_eq(pool, rv, pool, z_arg)
        }
    }
}

pub open spec fn spec_as_const_i64(pool: &TermPool, id: u32) -> Option<i64> {
    if !(spec_pool_wf(pool) && (id as int) < pool.nodes@.len()) {
        None
    } else {
        match pool.nodes@[id as int] {
            TermNode::ConstI64 { val } => Some(val),
            _ => None,
        }
    }
}

pub fn as_const_i64(pool: &TermPool, id: u32) -> (res: Option<i64>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_as_const_i64(pool, id),
{
    match pool.nodes[id as usize] {
        TermNode::ConstI64 { val } => Some(val),
        _ => None,
    }
}

pub open spec fn spec_as_cap_ptr(pool: &TermPool, id: u32) -> Option<(u32, u32, u32, u32, u32)> {
    match spec_is_op5(pool, id, DIALECT_CAP, OP_CAP_PTR, 0) {
        Some((a0, a1, a2, a3, a4)) => {
            match (
                spec_as_const_i64(pool, a0),
                spec_as_const_i64(pool, a1),
                spec_as_const_i64(pool, a2),
                spec_as_const_i64(pool, a3),
                spec_as_const_i64(pool, a4),
            ) {
                (Some(o), Some(off), Some(sp), Some(p), Some(g)) => {
                    if 0 <= o && o <= u32::MAX as i64
                        && 0 <= off && off <= u32::MAX as i64
                        && 0 <= sp && sp <= u32::MAX as i64
                        && 0 <= p && p <= 31i64
                        && 1 <= g && g <= u32::MAX as i64
                    {
                        Some((o as u32, off as u32, sp as u32, p as u32, g as u32))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        None => None,
    }
}

pub fn as_cap_ptr(pool: &TermPool, id: u32) -> (res: Option<(u32, u32, u32, u32, u32)>)
    requires
        spec_pool_wf(pool),
        (id as int) < pool.nodes@.len(),
    ensures
        res == spec_as_cap_ptr(pool, id),
{
    let (a0, a1, a2, a3, a4) = match as_op5(pool, id, DIALECT_CAP, OP_CAP_PTR, 0) {
        Some(t) => t,
        None => return None,
    };
    let o = match as_const_i64(pool, a0) {
        Some(v) if 0 <= v && v <= u32::MAX as i64 => v as u32,
        _ => return None,
    };
    let off = match as_const_i64(pool, a1) {
        Some(v) if 0 <= v && v <= u32::MAX as i64 => v as u32,
        _ => return None,
    };
    let sp = match as_const_i64(pool, a2) {
        Some(v) if 0 <= v && v <= u32::MAX as i64 => v as u32,
        _ => return None,
    };
    let p = match as_const_i64(pool, a3) {
        Some(v) if 0 <= v && v <= 31i64 => v as u32,
        _ => return None,
    };
    let g = match as_const_i64(pool, a4) {
        Some(v) if 1 <= v && v <= u32::MAX as i64 => v as u32,
        _ => return None,
    };
    Some((o, off, sp, p, g))
}

/// Verified equational rules for Twizzler-style object-relative capabilities (`DIALECT_CAP`):
/// 1. Attenuation fusion / evaluation: `atten(cap_ptr(o, off, sp, p, g), so, ss, rp) ≡ cap_ptr(o, off + so, ss, rp, g)`
/// 2. Attenuation load commutation: `load(mem, atten(c, so, ss, rp), idx) ≡ load(mem, c, so + idx)`
/// 3. Load-after-store forwarding (same capability + same idx): `load(store(mem, c, idx, v), c, idx) ≡ v`
/// 4. Disjoint load-after-store commutation (`o1 != o2` or `off1 + idx1 != off2 + idx2`)
/// 5. Dead store elimination before `secure_scrub`: `scrub(store(mem, c1, idx, v), c2) ≡ scrub(mem, c2)`
pub open spec fn spec_cap_reduce_valid(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> bool {
    if !(spec_pool_wf(pool)
        && (lhs_id as int) < pool.nodes@.len()
        && (rhs_id as int) < pool.nodes@.len())
    {
        false
    } else if let Some((c_id, so_id, ss_id, rp_id)) = spec_is_op4(pool, lhs_id, DIALECT_CAP, OP_CAP_ATTEN, 0) {
        match (
            spec_as_cap_ptr(pool, c_id),
            spec_as_const_i64(pool, so_id),
            spec_as_const_i64(pool, ss_id),
            spec_as_const_i64(pool, rp_id),
            spec_as_cap_ptr(pool, rhs_id),
        ) {
            (
                Some((o1, off1, sp1, p1, g1)),
                Some(so),
                Some(ss),
                Some(rp),
                Some((o2, off2, sp2, p2, g2)),
            ) => {
                0 <= so && 0 <= ss && 0 <= rp && rp <= 31
                    && (((rp as u32) & p1) == (rp as u32))
                    && so + ss <= sp1 as int
                    && (off1 as int) + so <= u32::MAX as int
                    && o2 == o1
                    && off2 as int == (off1 as int) + so
                    && sp2 as int == ss
                    && p2 == (rp as u32)
                    && g2 == g1
            }
            _ => false,
        }
    } else if let Some((mem_id, cap_id, idx_id)) = spec_is_op3(pool, lhs_id, DIALECT_CAP, OP_CAP_LOAD, 0) {
        // Rule 2: load(mem, atten(c, so, ss, rp), idx) ≡ load(mem, c, so + idx)
        let rule2 = match (
            spec_is_op4(pool, cap_id, DIALECT_CAP, OP_CAP_ATTEN, 0),
            spec_as_const_i64(pool, idx_id),
            spec_is_op3(pool, rhs_id, DIALECT_CAP, OP_CAP_LOAD, 0),
        ) {
            (Some((c_inner, so_id, ss_id, rp_id)), Some(idx), Some((rmem, rc, ridx_id))) => {
                match (
                    spec_as_const_i64(pool, so_id),
                    spec_as_const_i64(pool, ss_id),
                    spec_as_const_i64(pool, rp_id),
                    spec_as_const_i64(pool, ridx_id),
                ) {
                    (Some(so), Some(ss), Some(rp), Some(ridx)) => {
                        0 <= so && so <= u32::MAX as i64
                            && 0 <= ss && ss <= u32::MAX as i64
                            && 0 <= rp && rp <= 31
                            && (((rp as u32) & PERM_READ) != 0u32)
                            && 0 <= idx && idx < ss
                            && ridx == so + idx
                            && (rmem as int) < pool.nodes@.len()
                            && (rc as int) < pool.nodes@.len()
                            && spec_terms_struct_eq(pool, mem_id, pool, rmem)
                            && spec_terms_struct_eq(pool, c_inner, pool, rc)
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        // Rule 3 & 4: load(store(mem, c1, i1, v), c2, i2)
        let rule34 = match (
            spec_is_op4(pool, mem_id, DIALECT_CAP, OP_CAP_STORE, 0),
            spec_as_const_i64(pool, idx_id),
        ) {
            (Some((inner_mem, c1, i1_id, val_id)), Some(i2)) => {
                match (
                    spec_as_cap_ptr(pool, c1),
                    spec_as_const_i64(pool, i1_id),
                    spec_as_cap_ptr(pool, cap_id),
                ) {
                    (Some((o1, off1, sp1, p1, g1)), Some(i1), Some((o2, off2, sp2, p2, g2))) => {
                        let valid_wr = (p1 & PERM_WRITE) != 0u32 && 0 <= i1 && i1 < sp1 as int;
                        let valid_rd = (p2 & PERM_READ) != 0u32 && 0 <= i2 && i2 < sp2 as int;
                        let same_fwd = valid_wr && valid_rd
                            && o1 == o2 && g1 == g2
                            && off1 <= off2
                            && (off2 as int) + (sp2 as int) <= (off1 as int) + (sp1 as int)
                            && (off1 as int) + i1 == (off2 as int) + i2
                            && (val_id as int) < pool.nodes@.len()
                            && spec_terms_struct_eq(pool, rhs_id, pool, val_id);
                        let disjoint_comm = valid_wr && valid_rd
                            && (o1 != o2 || ((off1 as int) + i1 != (off2 as int) + i2))
                            && match spec_is_op3(pool, rhs_id, DIALECT_CAP, OP_CAP_LOAD, 0) {
                                Some((rm, rc2, ri2)) => {
                                    (rm as int) < pool.nodes@.len()
                                        && (rc2 as int) < pool.nodes@.len()
                                        && (ri2 as int) < pool.nodes@.len()
                                        && spec_terms_struct_eq(pool, inner_mem, pool, rm)
                                        && spec_terms_struct_eq(pool, cap_id, pool, rc2)
                                        && spec_terms_struct_eq(pool, idx_id, pool, ri2)
                                }
                                None => false,
                            };
                        same_fwd || disjoint_comm
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        rule2 || rule34
    } else if let Some((mem_id, scrub_cap)) = spec_is_op2(pool, lhs_id, DIALECT_CAP, OP_CAP_SCRUB, 0) {
        // Rule 5: scrub(store(mem, c1, i1, val), c2) ≡ scrub(mem, c2)
        match (
            spec_is_op4(pool, mem_id, DIALECT_CAP, OP_CAP_STORE, 0),
            spec_is_op2(pool, rhs_id, DIALECT_CAP, OP_CAP_SCRUB, 0),
        ) {
            (Some((inner_mem, c1, i1_id, _val_id)), Some((rm, rc2))) => {
                match (
                    spec_as_cap_ptr(pool, c1),
                    spec_as_const_i64(pool, i1_id),
                    spec_as_cap_ptr(pool, scrub_cap),
                ) {
                    (Some((o1, off1, sp1, p1, _g1)), Some(i1), Some((o2, off2, sp2, p2, _g2))) => {
                        o1 == o2
                            && off2 == 0u32
                            && (p1 & PERM_WRITE) != 0u32
                            && (p2 & PERM_SCRUB) != 0u32
                            && 0 <= i1 && i1 < sp1 as int
                            && (off1 as int) + i1 < sp2 as int
                            && (rm as int) < pool.nodes@.len()
                            && (rc2 as int) < pool.nodes@.len()
                            && spec_terms_struct_eq(pool, inner_mem, pool, rm)
                            && spec_terms_struct_eq(pool, scrub_cap, pool, rc2)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    } else {
        false
    }
}

pub fn check_cap_reduce(pool: &TermPool, lhs_id: u32, rhs_id: u32) -> (res: bool)
    requires
        spec_pool_wf(pool),
        (lhs_id as int) < pool.nodes@.len(),
        (rhs_id as int) < pool.nodes@.len(),
    ensures
        res == spec_cap_reduce_valid(pool, lhs_id, rhs_id),
{
    if let Some((c_id, so_id, ss_id, rp_id)) = as_op4(pool, lhs_id, DIALECT_CAP, OP_CAP_ATTEN, 0) {
        let (o1, off1, sp1, p1, g1) = match as_cap_ptr(pool, c_id) {
            Some(t) => t,
            None => return false,
        };
        let so = match as_const_i64(pool, so_id) {
            Some(v) if 0 <= v => v,
            _ => return false,
        };
        let ss = match as_const_i64(pool, ss_id) {
            Some(v) if 0 <= v => v,
            _ => return false,
        };
        let rp = match as_const_i64(pool, rp_id) {
            Some(v) if 0 <= v && v <= 31 => v,
            _ => return false,
        };
        let (o2, off2, sp2, p2, g2) = match as_cap_ptr(pool, rhs_id) {
            Some(t) => t,
            None => return false,
        };
        ((rp as u32) & p1) == (rp as u32)
            && so <= sp1 as i64
            && ss <= (sp1 as i64) - so
            && (off1 as i64) + so <= u32::MAX as i64
            && o2 == o1
            && (off2 as i64) == (off1 as i64) + so
            && (sp2 as i64) == ss
            && p2 == (rp as u32)
            && g2 == g1
    } else if let Some((mem_id, cap_id, idx_id)) = as_op3(pool, lhs_id, DIALECT_CAP, OP_CAP_LOAD, 0) {
        let rule2 = if let (Some((c_inner, so_id, ss_id, rp_id)), Some(idx), Some((rmem, rc, ridx_id))) = (
            as_op4(pool, cap_id, DIALECT_CAP, OP_CAP_ATTEN, 0),
            as_const_i64(pool, idx_id),
            as_op3(pool, rhs_id, DIALECT_CAP, OP_CAP_LOAD, 0),
        ) {
            if let (Some(so), Some(ss), Some(rp), Some(ridx)) = (
                as_const_i64(pool, so_id),
                as_const_i64(pool, ss_id),
                as_const_i64(pool, rp_id),
                as_const_i64(pool, ridx_id),
            ) {
                0 <= so && so <= u32::MAX as i64
                    && 0 <= ss && ss <= u32::MAX as i64
                    && 0 <= rp && rp <= 31
                    && (((rp as u32) & PERM_READ) != 0u32)
                    && 0 <= idx && idx < ss
                    && ridx == so + idx
                    && terms_struct_eq(pool, mem_id, pool, rmem)
                    && terms_struct_eq(pool, c_inner, pool, rc)
            } else {
                false
            }
        } else {
            false
        };
        let rule34 = if let (Some((inner_mem, c1, i1_id, val_id)), Some(i2)) = (
            as_op4(pool, mem_id, DIALECT_CAP, OP_CAP_STORE, 0),
            as_const_i64(pool, idx_id),
        ) {
            if let (Some((o1, off1, sp1, p1, g1)), Some(i1), Some((o2, off2, sp2, p2, g2))) = (
                as_cap_ptr(pool, c1),
                as_const_i64(pool, i1_id),
                as_cap_ptr(pool, cap_id),
            ) {
                let valid_wr = (p1 & PERM_WRITE) != 0u32 && 0 <= i1 && i1 < sp1 as i64;
                let valid_rd = (p2 & PERM_READ) != 0u32 && 0 <= i2 && i2 < sp2 as i64;
                let same_fwd = valid_wr && valid_rd
                    && o1 == o2 && g1 == g2
                    && off1 <= off2
                    && (off2 as i64) + (sp2 as i64) <= (off1 as i64) + (sp1 as i64)
                    && (off1 as i64) + i1 == (off2 as i64) + i2
                    && terms_struct_eq(pool, rhs_id, pool, val_id);
                let disjoint_comm = valid_wr && valid_rd
                    && (o1 != o2 || ((off1 as i64) + i1 != (off2 as i64) + i2))
                    && match as_op3(pool, rhs_id, DIALECT_CAP, OP_CAP_LOAD, 0) {
                        Some((rm, rc2, ri2)) => {
                            terms_struct_eq(pool, inner_mem, pool, rm)
                                && terms_struct_eq(pool, cap_id, pool, rc2)
                                && terms_struct_eq(pool, idx_id, pool, ri2)
                        }
                        None => false,
                    };
                same_fwd || disjoint_comm
            } else {
                false
            }
        } else {
            false
        };
        rule2 || rule34
    } else if let Some((mem_id, scrub_cap)) = as_op2(pool, lhs_id, DIALECT_CAP, OP_CAP_SCRUB, 0) {
        if let (Some((inner_mem, c1, i1_id, _val_id)), Some((rm, rc2))) = (
            as_op4(pool, mem_id, DIALECT_CAP, OP_CAP_STORE, 0),
            as_op2(pool, rhs_id, DIALECT_CAP, OP_CAP_SCRUB, 0),
        ) {
            if let (Some((o1, off1, sp1, p1, _g1)), Some(i1), Some((o2, off2, sp2, p2, _g2))) = (
                as_cap_ptr(pool, c1),
                as_const_i64(pool, i1_id),
                as_cap_ptr(pool, scrub_cap),
            ) {
                o1 == o2
                    && off2 == 0u32
                    && (p1 & PERM_WRITE) != 0u32
                    && (p2 & PERM_SCRUB) != 0u32
                    && 0 <= i1 && i1 < sp1 as i64
                    && (off1 as i64) + i1 < sp2 as i64
                    && terms_struct_eq(pool, inner_mem, pool, rm)
                    && terms_struct_eq(pool, scrub_cap, pool, rc2)
            } else {
                false
            }
        } else {
            false
        }
    } else {
        false
    }
}

#[verifier::opaque]
pub open spec fn spec_sub_step(proofs: &ProofPool, start: u32, k: int) -> u32 {
    proofs.sub_steps@[(start as int) + k]
}

pub proof fn lemma_sub_step_eq(proofs: &ProofPool, start: u32, k: int)
    ensures
        spec_sub_step(proofs, start, k) == proofs.sub_steps@[(start as int) + k],
{
    reveal(spec_sub_step);
}

/// Inductive semantic validity of a proof step `step_id` proving `lhs ≡ rhs`.
pub open spec fn spec_proof_valid(
    rules: &RuleBook,
    pool: &TermPool,
    proofs: &ProofPool,
    step_id: u32,
    lhs: u32,
    rhs: u32,
) -> bool
    decreases step_id,
{
    if !(spec_rulebook_wf(rules)
        && spec_pool_wf(pool)
        && (step_id as int) < proofs.steps@.len()
        && (lhs as int) < pool.nodes@.len()
        && (rhs as int) < pool.nodes@.len())
    {
        false
    } else {
        match proofs.steps@[step_id as int] {
            ProofStep::Refl { term } => {
                (term as int) < pool.nodes@.len() && lhs == term && rhs == term
            }
            ProofStep::Symm { sub } => {
                (sub as int) < (step_id as int)
                    && spec_proof_valid(rules, pool, proofs, sub, rhs, lhs)
            }
            ProofStep::Trans { left, right } => {
                (left as int) < (step_id as int)
                    && (right as int) < (step_id as int)
                    && (exists |mid1: u32, mid2: u32|
                        (mid1 as int) < pool.nodes@.len()
                            && (mid2 as int) < pool.nodes@.len()
                            && spec_terms_struct_eq(pool, mid1, pool, mid2)
                            && spec_proof_valid(rules, pool, proofs, left, lhs, mid1)
                            && spec_proof_valid(rules, pool, proofs, right, mid2, rhs))
            }
            ProofStep::Cong {
                dialect,
                op,
                bind_mask,
                steps_start,
                steps_len,
                lhs_op,
                rhs_op,
            } => {
                lhs == lhs_op && rhs == rhs_op
                    && (steps_start as int) + (steps_len as int) <= proofs.sub_steps@.len()
                    && match (pool.nodes@[lhs_op as int], pool.nodes@[rhs_op as int]) {
                        (
                            TermNode::Op {
                                dialect: d1,
                                op: o1,
                                bind_mask: b1,
                                args_start: s1,
                                args_len: l1,
                            },
                            TermNode::Op {
                                dialect: d2,
                                op: o2,
                                bind_mask: b2,
                                args_start: s2,
                                args_len: l2,
                            },
                        ) => {
                            d1 == dialect && o1 == op && b1 == bind_mask && l1 == steps_len
                                && d2 == dialect && o2 == op && b2 == bind_mask && l2 == steps_len
                                && (s1 as int) + (l1 as int) <= pool.args@.len()
                                && (s2 as int) + (l2 as int) <= pool.args@.len()
                                && (forall |k: int| 0 <= k && k < (steps_len as int) ==>
                                    (#[trigger] spec_sub_step(proofs, steps_start, k) as int) < (step_id as int)
                                    && (spec_arg(pool, s1, k) as int) < pool.nodes@.len()
                                    && (spec_arg(pool, s2, k) as int) < pool.nodes@.len()
                                    && spec_proof_valid(
                                        rules,
                                        pool,
                                        proofs,
                                        spec_sub_step(proofs, steps_start, k),
                                        spec_arg(pool, s1, k),
                                        spec_arg(pool, s2, k),
                                    ))
                        }
                        _ => false,
                    }
            }
            ProofStep::AxiomInst { rule_id, env_start, env_len, lhs_id, rhs_id } => {
                lhs == lhs_id && rhs == rhs_id
                    && (rule_id as int) < rules.rules@.len()
                    && (env_start as int) + (env_len as int) <= proofs.env_args@.len()
                    && spec_env_wf(
                        proofs.env_args@.subrange(env_start as int, (env_start as int) + (env_len as int)),
                        pool.nodes@.len(),
                    )
                    && spec_matches_inst(
                        &rules.pats,
                        rules.rules@[rule_id as int].lhs,
                        pool,
                        lhs_id,
                        proofs.env_args@.subrange(env_start as int, (env_start as int) + (env_len as int)),
                    )
                    && spec_matches_inst(
                        &rules.pats,
                        rules.rules@[rule_id as int].rhs,
                        pool,
                        rhs_id,
                        proofs.env_args@.subrange(env_start as int, (env_start as int) + (env_len as int)),
                    )
            }
            ProofStep::BetaReduce { lam_app, out_id } => {
                lhs == lam_app && rhs == out_id && spec_beta_valid(pool, lam_app, out_id)
            }
            ProofStep::ConstFold { lhs_id, rhs_id } => {
                lhs == lhs_id && rhs == rhs_id && spec_const_fold_valid(pool, lhs_id, rhs_id)
            }
            ProofStep::TreeReduce { lhs_id, rhs_id } => {
                lhs == lhs_id && rhs == rhs_id && spec_tree_reduce_valid(pool, lhs_id, rhs_id)
            }
            ProofStep::CapReduce { lhs_id, rhs_id } => {
                lhs == lhs_id && rhs == rhs_id && spec_cap_reduce_valid(pool, lhs_id, rhs_id)
            }
            ProofStep::TriageReduce { lhs_id, rhs_id } => {
                lhs == lhs_id && rhs == rhs_id && spec_triage_reduce_valid(pool, lhs_id, rhs_id)
            }
        }
    }
}

pub fn check_env_wf(env: &[(u32, u32)], num_nodes: usize) -> (res: bool)
    ensures
        res == spec_env_wf(env@, num_nodes as nat),
{
    let mut k: usize = 0;
    while k < env.len()
        invariant
            0 <= k <= env.len(),
            forall |j: int| 0 <= j && j < (k as int) ==>
                (#[trigger] env@[j].1 as int) < (num_nodes as int),
        decreases env.len() - k,
    {
        if (env[k].1 as usize) >= num_nodes {
            return false;
        }
        k += 1;
    }
    true
}

fn verify_step_memo(
    rules: &RuleBook,
    pool: &TermPool,
    proofs: &ProofPool,
    step_id: u32,
    memo: &mut Vec<Option<(u32, u32)>>,
) -> (res: Result<(u32, u32), ProofError>)
    requires
        spec_rulebook_wf(rules),
        spec_pool_wf(pool),
        proofs.steps@.len() <= MAX_PROOF_STEPS,
        (step_id as int) < proofs.steps@.len(),
        old(memo)@.len() == proofs.steps@.len(),
        forall |i: int| 0 <= i && i < old(memo)@.len() ==>
            match #[trigger] old(memo)@[i] {
                Some((l, r)) =>
                    (l as int) < pool.nodes@.len()
                    && (r as int) < pool.nodes@.len()
                    && spec_proof_valid(rules, pool, proofs, i as u32, l, r),
                None => true,
            },
    ensures
        final(memo)@.len() == proofs.steps@.len(),
        forall |i: int| 0 <= i && i < final(memo)@.len() ==>
            match #[trigger] final(memo)@[i] {
                Some((l, r)) =>
                    (l as int) < pool.nodes@.len()
                    && (r as int) < pool.nodes@.len()
                    && spec_proof_valid(rules, pool, proofs, i as u32, l, r),
                None => true,
            },
        match res {
            Ok((l, r)) =>
                (l as int) < pool.nodes@.len()
                && (r as int) < pool.nodes@.len()
                && spec_proof_valid(rules, pool, proofs, step_id, l, r),
            Err(_) => true,
        },
    decreases step_id,
{
    if let Some(cached) = memo[step_id as usize] {
        return Ok(cached);
    }
    let step = proofs.steps[step_id as usize];
    let n_nodes = pool.nodes.len();
    let out: (u32, u32) = match step {
        ProofStep::Refl { term } => {
            if (term as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            (term, term)
        }
        ProofStep::Symm { sub } => {
            if sub >= step_id {
                return Err(ProofError::CycleOrOrderViolation);
            }
            let (l, r) = match verify_step_memo(rules, pool, proofs, sub, memo) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            (r, l)
        }
        ProofStep::Trans { left, right } => {
            if left >= step_id || right >= step_id {
                return Err(ProofError::CycleOrOrderViolation);
            }
            let (l1, r1) = match verify_step_memo(rules, pool, proofs, left, memo) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            let (l2, r2) = match verify_step_memo(rules, pool, proofs, right, memo) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            if !terms_struct_eq(pool, r1, pool, l2) {
                return Err(ProofError::StructMismatch);
            }
            assert(spec_proof_valid(rules, pool, proofs, step_id, l1, r2)) by {
                assert((r1 as int) < pool.nodes@.len()
                    && (l2 as int) < pool.nodes@.len()
                    && spec_terms_struct_eq(pool, r1, pool, l2)
                    && spec_proof_valid(rules, pool, proofs, left, l1, r1)
                    && spec_proof_valid(rules, pool, proofs, right, l2, r2));
            };
            (l1, r2)
        }
        ProofStep::Cong {
            dialect,
            op,
            bind_mask,
            steps_start,
            steps_len,
            lhs_op,
            rhs_op,
        } => {
            if (lhs_op as usize) >= n_nodes || (rhs_op as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            let end_steps = match steps_start.checked_add(steps_len) {
                Some(e) => e,
                None => return Err(ProofError::OutOfBounds),
            };
            if (end_steps as usize) > proofs.sub_steps.len() {
                return Err(ProofError::OutOfBounds);
            }
            let (s1, s2) = match (pool.nodes[lhs_op as usize], pool.nodes[rhs_op as usize]) {
                (
                    TermNode::Op {
                        dialect: d1,
                        op: o1,
                        bind_mask: b1,
                        args_start: s1,
                        args_len: l1,
                    },
                    TermNode::Op {
                        dialect: d2,
                        op: o2,
                        bind_mask: b2,
                        args_start: s2,
                        args_len: l2,
                    },
                ) => {
                    if d1 != dialect || o1 != op || b1 != bind_mask || l1 != steps_len
                        || d2 != dialect || o2 != op || b2 != bind_mask || l2 != steps_len
                    {
                        return Err(ProofError::CongMismatch);
                    }
                    (s1, s2)
                }
                _ => return Err(ProofError::CongMismatch),
            };
            proof {
                lemma_op_wf(pool, lhs_op);
                lemma_op_wf(pool, rhs_op);
            }
            let mut k: u32 = 0;
            while k < steps_len
                invariant
                    0 <= k <= steps_len,
                    spec_rulebook_wf(rules),
                    spec_pool_wf(pool),
                    proofs.steps@.len() <= MAX_PROOF_STEPS,
                    (step_id as int) < proofs.steps@.len(),
                    (lhs_op as int) < pool.nodes@.len(),
                    (rhs_op as int) < pool.nodes@.len(),
                    (steps_start as int) + (steps_len as int) <= u32::MAX as int,
                    (steps_start as int) + (steps_len as int) <= proofs.sub_steps@.len(),
                    (s1 as int) + (steps_len as int) <= pool.args@.len(),
                    (s2 as int) + (steps_len as int) <= pool.args@.len(),
                    pool.nodes@[lhs_op as int] == (TermNode::Op {
                        dialect,
                        op,
                        bind_mask,
                        args_start: s1,
                        args_len: steps_len,
                    }),
                    pool.nodes@[rhs_op as int] == (TermNode::Op {
                        dialect,
                        op,
                        bind_mask,
                        args_start: s2,
                        args_len: steps_len,
                    }),
                    memo@.len() == proofs.steps@.len(),
                    forall |i: int| 0 <= i && i < memo@.len() ==>
                        match #[trigger] memo@[i] {
                            Some((l, r)) =>
                                (l as int) < pool.nodes@.len()
                                && (r as int) < pool.nodes@.len()
                                && spec_proof_valid(rules, pool, proofs, i as u32, l, r),
                            None => true,
                        },
                    forall |j: int| 0 <= j && j < (k as int) ==>
                        (#[trigger] spec_sub_step(proofs, steps_start, j) as int) < (step_id as int)
                        && (spec_arg(pool, s1, j) as int) < pool.nodes@.len()
                        && (spec_arg(pool, s2, j) as int) < pool.nodes@.len()
                        && spec_proof_valid(
                            rules,
                            pool,
                            proofs,
                            spec_sub_step(proofs, steps_start, j),
                            spec_arg(pool, s1, j),
                            spec_arg(pool, s2, j),
                        ),
                decreases steps_len - k,
            {
                let sub_id = proofs.sub_steps[(steps_start as usize) + (k as usize)];
                if sub_id >= step_id {
                    return Err(ProofError::CycleOrOrderViolation);
                }
                let (cl, cr) = match verify_step_memo(rules, pool, proofs, sub_id, memo) {
                    Ok(p) => p,
                    Err(e) => return Err(e),
                };
                let lc = pool.args[(s1 as usize) + (k as usize)];
                let rc = pool.args[(s2 as usize) + (k as usize)];
                proof {
                    lemma_op_child_lt(pool, lhs_op, s1, steps_len, k as int);
                    lemma_op_child_lt(pool, rhs_op, s2, steps_len, k as int);
                    lemma_sub_step_eq(proofs, steps_start, k as int);
                }
                if cl != lc || cr != rc {
                    return Err(ProofError::CongMismatch);
                }
                proof {
                    assert forall |j: int| 0 <= j && j < ((k + 1) as int) implies
                        (#[trigger] spec_sub_step(proofs, steps_start, j) as int) < (step_id as int)
                        && (spec_arg(pool, s1, j) as int) < pool.nodes@.len()
                        && (spec_arg(pool, s2, j) as int) < pool.nodes@.len()
                        && spec_proof_valid(
                            rules,
                            pool,
                            proofs,
                            spec_sub_step(proofs, steps_start, j),
                            spec_arg(pool, s1, j),
                            spec_arg(pool, s2, j),
                        ) by {
                        if j < (k as int) {
                            let _x = spec_sub_step(proofs, steps_start, j);
                        } else {
                            assert(j == k as int);
                        }
                    };
                }
                k += 1;
            }
            assert(spec_proof_valid(rules, pool, proofs, step_id, lhs_op, rhs_op)) by {
                assert forall |j: int| 0 <= j && j < (steps_len as int) implies
                    (#[trigger] spec_sub_step(proofs, steps_start, j) as int) < (step_id as int)
                    && (spec_arg(pool, s1, j) as int) < pool.nodes@.len()
                    && (spec_arg(pool, s2, j) as int) < pool.nodes@.len()
                    && spec_proof_valid(
                        rules,
                        pool,
                        proofs,
                        spec_sub_step(proofs, steps_start, j),
                        spec_arg(pool, s1, j),
                        spec_arg(pool, s2, j),
                    ) by {
                    let _x = spec_sub_step(proofs, steps_start, j);
                };
            };
            (lhs_op, rhs_op)
        }
        ProofStep::AxiomInst { rule_id, env_start, env_len, lhs_id, rhs_id } => {
            if (rule_id as usize) >= rules.rules.len()
                || (lhs_id as usize) >= n_nodes
                || (rhs_id as usize) >= n_nodes
            {
                return Err(ProofError::OutOfBounds);
            }
            let end_env = match env_start.checked_add(env_len) {
                Some(e) => e,
                None => return Err(ProofError::OutOfBounds),
            };
            if (end_env as usize) > proofs.env_args.len() {
                return Err(ProofError::OutOfBounds);
            }
            let rule = rules.rules[rule_id as usize];
            let env_slice = vstd::slice::slice_subrange(
                proofs.env_args.as_slice(),
                env_start as usize,
                end_env as usize,
            );
            assert(env_slice@ =~= proofs.env_args@.subrange(env_start as int, end_env as int));
            if !check_env_wf(env_slice, n_nodes) {
                return Err(ProofError::OutOfBounds);
            }
            if !matches_inst(&rules.pats, rule.lhs, pool, lhs_id, env_slice)
                || !matches_inst(&rules.pats, rule.rhs, pool, rhs_id, env_slice)
            {
                return Err(ProofError::AxiomMismatch);
            }
            (lhs_id, rhs_id)
        }
        ProofStep::BetaReduce { lam_app, out_id } => {
            if (lam_app as usize) >= n_nodes || (out_id as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            if !check_beta_reduce(pool, lam_app, out_id) {
                return Err(ProofError::BetaMismatch);
            }
            (lam_app, out_id)
        }
        ProofStep::ConstFold { lhs_id, rhs_id } => {
            if (lhs_id as usize) >= n_nodes || (rhs_id as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            if !check_const_fold(pool, lhs_id, rhs_id) {
                return Err(ProofError::ConstFoldMismatch);
            }
            (lhs_id, rhs_id)
        }
        ProofStep::TreeReduce { lhs_id, rhs_id } => {
            if (lhs_id as usize) >= n_nodes || (rhs_id as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            if !check_tree_reduce(pool, lhs_id, rhs_id) {
                return Err(ProofError::TreeReduceMismatch);
            }
            (lhs_id, rhs_id)
        }
        ProofStep::CapReduce { lhs_id, rhs_id } => {
            if (lhs_id as usize) >= n_nodes || (rhs_id as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            if !check_cap_reduce(pool, lhs_id, rhs_id) {
                return Err(ProofError::CapReduceMismatch);
            }
            (lhs_id, rhs_id)
        }
        ProofStep::TriageReduce { lhs_id, rhs_id } => {
            if (lhs_id as usize) >= n_nodes || (rhs_id as usize) >= n_nodes {
                return Err(ProofError::OutOfBounds);
            }
            if !check_triage_reduce(pool, lhs_id, rhs_id) {
                return Err(ProofError::TriageReduceMismatch);
            }
            (lhs_id, rhs_id)
        }
    };
    memo.set(step_id as usize, Some(out));
    Ok(out)
}

pub fn verify_proof(
    rules: &RuleBook,
    pool: &TermPool,
    proofs: &ProofPool,
    root_id: u32,
) -> (res: Result<(u32, u32), ProofError>)
    requires
        spec_rulebook_wf(rules),
        spec_pool_wf(pool),
    ensures
        match res {
            Ok((l, r)) =>
                (root_id as int) < proofs.steps@.len()
                && (l as int) < pool.nodes@.len()
                && (r as int) < pool.nodes@.len()
                && spec_proof_valid(rules, pool, proofs, root_id, l, r),
            Err(_) => true,
        },
{
    if proofs.steps.len() > MAX_PROOF_STEPS {
        return Err(ProofError::TooManySteps);
    }
    if (root_id as usize) >= proofs.steps.len() {
        return Err(ProofError::OutOfBounds);
    }
    let n = proofs.steps.len();
    let mut memo: Vec<Option<(u32, u32)>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == proofs.steps@.len(),
            memo@.len() == i as int,
            forall |j: int| 0 <= j && j < (i as int) ==> memo@[j] is None,
        decreases n - i,
    {
        memo.push(None);
        i += 1;
    }
    verify_step_memo(rules, pool, proofs, root_id, &mut memo)
}

} // verus!
