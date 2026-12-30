use std::collections::HashMap;

use crate::cap::{attenuate, CapError, CapHeap, CapPtr};
use crate::dialect::{
    eval_arith_with_proof, tree_eval_with_proof, triage_eval_with_proof, ProofBuilder, TermBuilder,
    RULE_SSA_ADD, RULE_SSA_MUL, RULE_SSA_NEG, RULE_SSA_RET, RULE_SSA_SUB,
};
use crate::egraph::EGraph;
use crate::proof::{
    verify_proof, ProofError, ProofPool, RuleBook, DIALECT_ARITH, DIALECT_CAP,
    DIALECT_CORE, DIALECT_SSA, DIALECT_TREE, DIALECT_TRIAGE, OP_ARITH_ADD, OP_ARITH_MUL,
    OP_ARITH_NEG, OP_ARITH_SUB, OP_CAP_ALLOC, OP_CAP_ATTEN, OP_CAP_FOT_DEREF, OP_CAP_LOAD,
    OP_CAP_PTR, OP_CAP_SCRUB, OP_CAP_STORE, OP_CORE_APP, OP_CORE_FST, OP_CORE_LAM, OP_CORE_LET,
    OP_CORE_PAIR, OP_CORE_SND, OP_SSA_ADD, OP_SSA_LET, OP_SSA_MUL, OP_SSA_NEG, OP_SSA_RET,
    OP_SSA_SUB, OP_TREE_APP, OP_TRIAGE_APP,
};
use crate::term::{terms_struct_eq, TermNode, TermPool};

// ============================================================================
// L3a: Verified Bracket Abstraction (Core λ-Calculus -> Pure Tree Calculus Δ)
// ============================================================================

#[derive(Clone, Debug)]
enum AbsTerm {
    BVar(u32),
    Node(u32), // raw concrete term id in TermPool (closed wrt bound vars)
    App(Box<AbsTerm>, Box<AbsTerm>),
}

fn to_abs_term(pool: &mut TermPool, id: u32, depth: u32) -> Result<AbsTerm, String> {
    match pool.nodes[id as usize] {
        TermNode::BVar { idx } => {
            if idx < depth {
                Ok(AbsTerm::BVar(idx))
            } else {
                // Free BVar outside lambda; represent shifted down or leaf
                Ok(AbsTerm::Node(id))
            }
        }
        TermNode::ConstI64 { .. } | TermNode::ConstSym { .. } => Ok(AbsTerm::Node(id)),
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_APP && bind_mask == 0 && args_len == 2 => {
            let f = pool.args[args_start as usize];
            let x = pool.args[(args_start as usize) + 1];
            let af = to_abs_term(pool, f, depth)?;
            let ax = to_abs_term(pool, x, depth)?;
            Ok(AbsTerm::App(Box::new(af), Box::new(ax)))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_LAM && bind_mask == 1 && args_len == 1 => {
            let body = pool.args[args_start as usize];
            let inner = to_abs_term(pool, body, depth + 1)?;
            Ok(abstract_var(&inner, pool))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_TREE && op == OP_TREE_APP && bind_mask == 0 && args_len == 2 => {
            let f = pool.args[args_start as usize];
            let x = pool.args[(args_start as usize) + 1];
            let af = to_abs_term(pool, f, depth)?;
            let ax = to_abs_term(pool, x, depth)?;
            Ok(AbsTerm::App(Box::new(af), Box::new(ax)))
        }
        _ => Ok(AbsTerm::Node(id)),
    }
}

fn contains_bvar(t: &AbsTerm, target: u32) -> bool {
    match t {
        AbsTerm::BVar(i) => *i == target,
        AbsTerm::Node(_) => false,
        AbsTerm::App(f, x) => contains_bvar(f, target) || contains_bvar(x, target),
    }
}

fn decr_bvar(t: &AbsTerm) -> AbsTerm {
    match t {
        AbsTerm::BVar(i) => {
            assert!(*i > 0);
            AbsTerm::BVar(*i - 1)
        }
        AbsTerm::Node(id) => AbsTerm::Node(*id),
        AbsTerm::App(f, x) => AbsTerm::App(Box::new(decr_bvar(f)), Box::new(decr_bvar(x))),
    }
}

fn mk_tree_k(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let k = b.tree_k();
    *pool = b.into_pool();
    k
}

fn mk_tree_i(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let i = b.tree_i();
    *pool = b.into_pool();
    i
}

fn mk_tree_s(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let s = b.tree_s();
    *pool = b.into_pool();
    s
}

/// Bracket abstraction eliminating `BVar(0)` via pure Tree Calculus combinators `{I, K, S}`
/// constructed exclusively from `Δ` (`OP_TREE_LEAF`) and `OP_TREE_APP`.
fn abstract_var(t: &AbsTerm, pool: &mut TermPool) -> AbsTerm {
    match t {
        AbsTerm::BVar(0) => {
            let i = mk_tree_i(pool);
            AbsTerm::Node(i)
        }
        AbsTerm::BVar(idx) => {
            let k = mk_tree_k(pool);
            AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(AbsTerm::BVar(*idx - 1)))
        }
        AbsTerm::Node(id) => {
            let k = mk_tree_k(pool);
            AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(AbsTerm::Node(*id)))
        }
        AbsTerm::App(f, x) => {
            if !contains_bvar(f, 0) && !contains_bvar(x, 0) {
                let k = mk_tree_k(pool);
                let df = decr_bvar(f);
                let dx = decr_bvar(x);
                AbsTerm::App(
                    Box::new(AbsTerm::Node(k)),
                    Box::new(AbsTerm::App(Box::new(df), Box::new(dx))),
                )
            } else if !contains_bvar(f, 0) && matches!(x.as_ref(), AbsTerm::BVar(0)) {
                // Eta reduction: λv. f v  ==>  f
                decr_bvar(f)
            } else {
                let s = mk_tree_s(pool);
                let af = abstract_var(f, pool);
                let ax = abstract_var(x, pool);
                AbsTerm::App(
                    Box::new(AbsTerm::App(Box::new(AbsTerm::Node(s)), Box::new(af))),
                    Box::new(ax),
                )
            }
        }
    }
}

fn materialize_abs(t: &AbsTerm, pool: &mut TermPool) -> u32 {
    match t {
        AbsTerm::BVar(i) => pool.push_leaf(TermNode::BVar { idx: *i }).unwrap(),
        AbsTerm::Node(id) => *id,
        AbsTerm::App(f, x) => {
            let fid = materialize_abs(f, pool);
            let xid = materialize_abs(x, pool);
            pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[fid, xid]).unwrap()
        }
    }
}

/// Lowers any `core` λ-term `term_id` into pure Tree Calculus (`Δ`) combinators!
pub fn lower_core_to_tree(pool: &mut TermPool, term_id: u32) -> Result<u32, String> {
    let abs = to_abs_term(pool, term_id, 0)?;
    Ok(materialize_abs(&abs, pool))
}

// ============================================================================
// L4b: 5-Rule Triage Calculus (`▽`) Denotation & Jet Soundness Oracle
// ============================================================================

fn mk_triage_k(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let k = b.triage_k();
    *pool = b.into_pool();
    k
}

fn mk_triage_i(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let i = b.triage_i();
    *pool = b.into_pool();
    i
}

fn mk_triage_fst_comb(pool: &mut TermPool) -> u32 {
    let mut tb = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let out = tb.triage_fst_comb();
    *pool = tb.into_pool();
    out
}

fn mk_triage_snd_comb(pool: &mut TermPool) -> u32 {
    let mut tb = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let out = tb.triage_snd_comb();
    *pool = tb.into_pool();
    out
}

fn to_triage_abs_term(pool: &mut TermPool, id: u32, depth: u32) -> Result<AbsTerm, String> {
    match pool.nodes[id as usize] {
        TermNode::BVar { idx } => Ok(AbsTerm::BVar(idx)),
        TermNode::ConstI64 { .. } | TermNode::ConstSym { .. } => Ok(AbsTerm::Node(id)),
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_APP && bind_mask == 0 && args_len == 2 => {
            let f = pool.args[args_start as usize];
            let x = pool.args[(args_start as usize) + 1];
            let af = to_triage_abs_term(pool, f, depth)?;
            let ax = to_triage_abs_term(pool, x, depth)?;
            Ok(AbsTerm::App(Box::new(af), Box::new(ax)))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_LAM && bind_mask == 1 && args_len == 1 => {
            let body = pool.args[args_start as usize];
            let inner = to_triage_abs_term(pool, body, depth + 1)?;
            Ok(abstract_triage_var(&inner, pool))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_LET && bind_mask == 2 && args_len == 2 => {
            let val = pool.args[args_start as usize];
            let body = pool.args[(args_start as usize) + 1];
            let aval = to_triage_abs_term(pool, val, depth)?;
            let abody = to_triage_abs_term(pool, body, depth + 1)?;
            let lam = abstract_triage_var(&abody, pool);
            Ok(AbsTerm::App(Box::new(lam), Box::new(aval)))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_PAIR && bind_mask == 0 && args_len == 2 => {
            let a = pool.args[args_start as usize];
            let b = pool.args[(args_start as usize) + 1];
            let aa = to_triage_abs_term(pool, a, depth)?;
            let ab = to_triage_abs_term(pool, b, depth)?;
            let mut tb = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
            let d = tb.nabla();
            *pool = tb.into_pool();
            Ok(AbsTerm::App(
                Box::new(AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(aa))),
                Box::new(ab),
            ))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_FST && bind_mask == 0 && args_len == 1 => {
            let p = pool.args[args_start as usize];
            let ap = to_triage_abs_term(pool, p, depth)?;
            let fst_c = mk_triage_fst_comb(pool);
            Ok(AbsTerm::App(Box::new(AbsTerm::Node(fst_c)), Box::new(ap)))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_CORE && op == OP_CORE_SND && bind_mask == 0 && args_len == 1 => {
            let p = pool.args[args_start as usize];
            let ap = to_triage_abs_term(pool, p, depth)?;
            let snd_c = mk_triage_snd_comb(pool);
            Ok(AbsTerm::App(Box::new(AbsTerm::Node(snd_c)), Box::new(ap)))
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_TRIAGE && op == OP_TRIAGE_APP && bind_mask == 0 && args_len == 2 => {
            let f = pool.args[args_start as usize];
            let x = pool.args[(args_start as usize) + 1];
            let af = to_triage_abs_term(pool, f, depth)?;
            let ax = to_triage_abs_term(pool, x, depth)?;
            Ok(AbsTerm::App(Box::new(af), Box::new(ax)))
        }
        _ => Ok(AbsTerm::Node(id)),
    }
}

fn mk_triage_nabla(pool: &mut TermPool) -> u32 {
    let mut b = TermBuilder::from_pool(std::mem::replace(pool, TermPool::new()));
    let d = b.nabla();
    *pool = b.into_pool();
    d
}

fn abstract_triage_var(t: &AbsTerm, pool: &mut TermPool) -> AbsTerm {
    match t {
        AbsTerm::BVar(0) => AbsTerm::Node(mk_triage_i(pool)),
        AbsTerm::BVar(idx) => {
            let k = mk_triage_k(pool);
            AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(AbsTerm::BVar(*idx - 1)))
        }
        AbsTerm::Node(id) => {
            let k = mk_triage_k(pool);
            AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(AbsTerm::Node(*id)))
        }
        AbsTerm::App(f, x) => {
            let has_f = contains_bvar(f, 0);
            let has_x = contains_bvar(x, 0);
            if !has_f && !has_x {
                let k = mk_triage_k(pool);
                let df = decr_bvar(f);
                let dx = decr_bvar(x);
                AbsTerm::App(
                    Box::new(AbsTerm::Node(k)),
                    Box::new(AbsTerm::App(Box::new(df), Box::new(dx))),
                )
            } else if !has_f && matches!(x.as_ref(), AbsTerm::BVar(0)) {
                // Eta reduction: λv. f v ==> f
                decr_bvar(f)
            } else if !has_f && has_x {
                // Turner B in 5-rule Triage: ((▽ (▽ (K df))) ax) z -> df (ax z)
                let d = mk_triage_nabla(pool);
                let k = mk_triage_k(pool);
                let df = decr_bvar(f);
                let ax = abstract_triage_var(x, pool);
                let k_df = AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(df));
                let d_kdf = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(k_df));
                let dd_kdf = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(d_kdf));
                AbsTerm::App(Box::new(dd_kdf), Box::new(ax))
            } else if has_f && !has_x {
                // Turner C in 5-rule Triage: ((▽ (▽ af)) (K dx)) z -> (af z) dx
                let d = mk_triage_nabla(pool);
                let k = mk_triage_k(pool);
                let dx = decr_bvar(x);
                let af = abstract_triage_var(f, pool);
                let d_af = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(af));
                let dd_af = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(d_af));
                let k_dx = AbsTerm::App(Box::new(AbsTerm::Node(k)), Box::new(dx));
                AbsTerm::App(Box::new(dd_af), Box::new(k_dx))
            } else {
                // Direct S fork: ((▽ (▽ af)) ax) z -> (af z) (ax z)
                let d = mk_triage_nabla(pool);
                let af = abstract_triage_var(f, pool);
                let ax = abstract_triage_var(x, pool);
                let d_af = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(af));
                let dd_af = AbsTerm::App(Box::new(AbsTerm::Node(d)), Box::new(d_af));
                AbsTerm::App(Box::new(dd_af), Box::new(ax))
            }
        }
    }
}

fn materialize_triage_abs(t: &AbsTerm, pool: &mut TermPool) -> u32 {
    match t {
        AbsTerm::BVar(i) => pool.push_leaf(TermNode::BVar { idx: *i }).unwrap(),
        AbsTerm::Node(id) => *id,
        AbsTerm::App(f, x) => {
            let fid = materialize_triage_abs(f, pool);
            let xid = materialize_triage_abs(x, pool);
            pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[fid, xid]).unwrap()
        }
    }
}

/// Denotes a `DIALECT_CORE` term (`lam`/`app`/`let`/`pair`/`fst`/`snd`) into the 5-rule
/// Triage Calculus (`DIALECT_TRIAGE`, `▽`).
pub fn denote_core_to_triage(pool: &mut TermPool, core_id: u32) -> Result<u32, String> {
    let abs = to_triage_abs_term(pool, core_id, 0)?;
    Ok(materialize_triage_abs(&abs, pool))
}

/// Certifies a fast-path equivalence (`lhs_core ≡ rhs_core`) against the 5-rule Triage (`▽`)
/// denotational semantics!
///
/// 1. Fast compilation path (`core`/`arith`/`ssa`) proves `lhs_core ≡ rhs_core` directly in
///    `EGraph::prove_equiv` (no `▽` expansion during normal compilation).
/// 2. Semantic oracle denotes both `lhs_core` and `rhs_core` into 5-rule `DIALECT_TRIAGE`,
///    applies `sample_triage_args`, reduces both via `triage_eval_with_proof`, verifies both
///    `TriageReduce` proof trees via `verify_proof`, and confirms identical Triage normal forms.
pub fn verify_jet_against_triage(
    pool: &mut TermPool,
    rules: &RuleBook,
    lhs_core: u32,
    rhs_core: u32,
    sample_triage_args: &[u32],
    triage_fuel: usize,
) -> Result<(EGraph, ProofPool, u32, u32, u32), String> {
    let mut eg = EGraph::new();
    let l_nid = eg.add_term(pool, lhs_core);
    let r_nid = eg.add_term(pool, rhs_core);
    let (fast_proofs, fast_root) = eg
        .prove_equiv(rules, l_nid, r_nid, 12)
        .map_err(|e| format!("fast proof error: {:?}", e))?
        .ok_or_else(|| "fast e-graph could not prove lhs_core ≡ rhs_core".to_string())?;

    let mut lhs_t = denote_core_to_triage(pool, lhs_core)?;
    let mut rhs_t = denote_core_to_triage(pool, rhs_core)?;
    for &arg in sample_triage_args {
        lhs_t = pool
            .push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[lhs_t, arg])
            .ok_or_else(|| "pool full".to_string())?;
        rhs_t = pool
            .push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[rhs_t, arg])
            .ok_or_else(|| "pool full".to_string())?;
    }

    let mut pb_l = ProofBuilder::new();
    let (lhs_nf, pl_root) = triage_eval_with_proof(pool, &mut pb_l, lhs_t, triage_fuel);
    let pl_pool = pb_l.into_pool();
    verify_proof(rules, pool, &pl_pool, pl_root)
        .map_err(|e| format!("lhs triage proof error: {:?}", e))?;

    let mut pb_r = ProofBuilder::new();
    let (rhs_nf, pr_root) = triage_eval_with_proof(pool, &mut pb_r, rhs_t, triage_fuel);
    let pr_pool = pb_r.into_pool();
    verify_proof(rules, pool, &pr_pool, pr_root)
        .map_err(|e| format!("rhs triage proof error: {:?}", e))?;

    if !terms_struct_eq(pool, lhs_nf, pool, rhs_nf) {
        return Err("triage normal forms diverge!".to_string());
    }
    Ok((eg, fast_proofs, fast_root, lhs_nf, rhs_nf))
}

/// Universally certifies a jet equivalence (`lhs_core ≡ rhs_core`) without pointwise sample
/// arguments: proves `lhs_core ≡ rhs_core` in `EGraph`, verifies the certificate through
/// Verus `verify_proof`, and mints a first-class `PfWitness` inhabiting `Pf[lhs = rhs]`.
pub fn verify_jet_universal(
    pool: &TermPool,
    rules: &RuleBook,
    lhs_core: u32,
    rhs_core: u32,
) -> Result<(EGraph, ProofPool, u32, crate::dialect::PfWitness), String> {
    let mut eg = EGraph::new();
    let l_nid = eg.add_term(pool, lhs_core);
    let r_nid = eg.add_term(pool, rhs_core);
    let (proofs, root) = eg
        .prove_equiv(rules, l_nid, r_nid, 12)
        .map_err(|e| format!("universal jet proof error: {:?}", e))?
        .ok_or_else(|| "e-graph could not universally prove lhs_core ≡ rhs_core".to_string())?;
    let witness = crate::dialect::mint_pf_witness(rules, &eg.pool, &proofs, root)
        .map_err(|e| format!("Pf[J] jet verification failed: {:?}", e))?;
    Ok((eg, proofs, root, witness))
}

/// Normalizes a pure `core` application `(f @ args[0] @ ... @ args[k-1])` using β-reduction
/// and `(compiled_tree @ args[0] @ ... @ args[k-1])` using `tree` `Δ`-reduction, proving both
/// evaluate to the exact same normal form via `verify_proof`!
pub fn lower_and_prove_core_app_equiv(
    rules: &RuleBook,
    pool: &mut TermPool,
    core_lam: u32,
    args: &[u32],
    max_steps: usize,
) -> Result<(u32, u32, ProofPool, u32), ProofError> {
    let tree_comb = lower_core_to_tree(pool, core_lam).expect("lower_core_to_tree failed");
    let mut core_app = core_lam;
    let mut tree_app = tree_comb;
    for &arg in args {
        core_app = pool
            .push_op(DIALECT_CORE, OP_CORE_APP, 0, &[core_app, arg])
            .unwrap();
        tree_app = pool
            .push_op(DIALECT_TREE, OP_TREE_APP, 0, &[tree_app, arg])
            .unwrap();
    }

    let mut pb = ProofBuilder::new();
    // 1. Evaluate `core_app` by β-reduction until normal form.
    let mut cur_core = core_app;
    let mut p_core = pb.refl(core_app);
    for _ in 0..max_steps {
        if let Some((next_core, step_p)) = beta_step_any(pool, &mut pb, cur_core) {
            cur_core = next_core;
            p_core = pb.trans(p_core, step_p);
        } else {
            break;
        }
    }

    // 2. Evaluate `tree_app` by Tree Calculus `Δ` reduction.
    let (nf_tree, p_tree) = tree_eval_with_proof(pool, &mut pb, tree_app, max_steps);
    let p_tree_symm = pb.symm(p_tree);
    let full_p = pb.trans(p_core, p_tree_symm);
    let proofs = pb.into_pool();
    verify_proof(rules, pool, &proofs, full_p)?;
    Ok((tree_comb, nf_tree, proofs, full_p))
}

fn beta_step_any(pool: &mut TermPool, pb: &mut ProofBuilder, id: u32) -> Option<(u32, u32)> {
    match pool.nodes[id as usize] {
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } => {
            if dialect == DIALECT_CORE && op == OP_CORE_APP && bind_mask == 0 && args_len == 2 {
                let f = pool.args[args_start as usize];
                let a = pool.args[(args_start as usize) + 1];
                if let TermNode::Op {
                    dialect: fd,
                    op: fo,
                    bind_mask: fb,
                    args_start: fs,
                    args_len: fl,
                } = pool.nodes[f as usize]
                {
                    if fd == DIALECT_CORE && fo == OP_CORE_LAM && fb == 1 && fl == 1 {
                        let body = pool.args[fs as usize];
                        let out = pool.subst_bvar(body, a, 0, 0)?;
                        let p = pb.beta_reduce(id, out);
                        return Some((out, p));
                    }
                }
            }
            let children: Vec<u32> = (0..args_len)
                .map(|k| pool.args[(args_start as usize) + (k as usize)])
                .collect();
            for (idx, &cid) in children.iter().enumerate() {
                if let Some((new_c, cp)) = beta_step_any(pool, pb, cid) {
                    let mut new_children = children.clone();
                    new_children[idx] = new_c;
                    let new_id = pool.push_op(dialect, op, bind_mask, &new_children).unwrap();
                    let sub_ps: Vec<u32> = (0..children.len())
                        .map(|k| if k == idx { cp } else { pb.refl(children[k]) })
                        .collect();
                    let cong_p = pb.cong(dialect, op, bind_mask, &sub_ps, id, new_id);
                    return Some((new_id, cong_p));
                }
            }
            None
        }
        _ => None,
    }
}

// ============================================================================
// L3b: Verified Arith -> SSA (ANF Let-Chain IR) Lowering + Translation Proof
// ============================================================================

#[derive(Clone, Debug)]
enum SsaRhs {
    Const(i64),
    Sym(u32),
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    Neg(u32),
}

fn lower_arith_to_anf(
    pool: &mut TermPool,
    id: u32,
    bindings: &mut Vec<SsaRhs>,
) -> Result<u32, String> {
    match pool.nodes[id as usize] {
        TermNode::ConstI64 { val } => {
            let slot = bindings.len() as u32;
            bindings.push(SsaRhs::Const(val));
            Ok(slot)
        }
        TermNode::ConstSym { sym } => {
            let slot = bindings.len() as u32;
            bindings.push(SsaRhs::Sym(sym));
            Ok(slot)
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_ARITH && bind_mask == 0 => match (op, args_len) {
            (OP_ARITH_NEG, 1) => {
                let c0 = pool.args[args_start as usize];
                let r0 = lower_arith_to_anf(pool, c0, bindings)?;
                let slot = bindings.len() as u32;
                bindings.push(SsaRhs::Neg(r0));
                Ok(slot)
            }
            (OP_ARITH_ADD, 2) | (OP_ARITH_SUB, 2) | (OP_ARITH_MUL, 2) => {
                let c0 = pool.args[args_start as usize];
                let c1 = pool.args[(args_start as usize) + 1];
                let r0 = lower_arith_to_anf(pool, c0, bindings)?;
                let r1 = lower_arith_to_anf(pool, c1, bindings)?;
                let slot = bindings.len() as u32;
                let rhs = match op {
                    OP_ARITH_ADD => SsaRhs::Add(r0, r1),
                    OP_ARITH_SUB => SsaRhs::Sub(r0, r1),
                    OP_ARITH_MUL => SsaRhs::Mul(r0, r1),
                    _ => unreachable!(),
                };
                bindings.push(rhs);
                Ok(slot)
            }
            _ => Err(format!("unsupported arith op {} in SSA lowering", op)),
        },
        _ => Err("unsupported non-arith node in SSA lowering".to_string()),
    }
}

fn slot_to_bvar(pool: &mut TermPool, current_depth: usize, slot: u32) -> u32 {
    let idx = (current_depth - 1 - (slot as usize)) as u32;
    pool.push_leaf(TermNode::BVar { idx }).unwrap()
}

/// Lowers an `arith` expression `arith_id` into flat linear `DIALECT_SSA` (`OP_SSA_LET`
/// chain ending in `OP_SSA_RET(BVar(0))`), AND generates a **Verus-verified `ProofPool`
/// proof** that `arith_id ≡ ssa_id`!
pub fn lower_arith_to_ssa_with_proof(
    rules: &RuleBook,
    pool: &mut TermPool,
    arith_id: u32,
) -> Result<(u32, ProofPool, u32), ProofError> {
    let mut bindings = Vec::new();
    let last_slot = lower_arith_to_anf(pool, arith_id, &mut bindings)
        .expect("lower_arith_to_anf failed");
    assert_eq!(last_slot as usize, bindings.len() - 1);

    // Build nested `ssa_let(rhs_k, ... ssa_ret(BVar(0)))` inside-out!
    let mut cur_body = {
        let bv0 = pool.push_leaf(TermNode::BVar { idx: 0 }).unwrap();
        pool.push_op(DIALECT_SSA, OP_SSA_RET, 0, &[bv0]).unwrap()
    };
    for depth in (1..=bindings.len()).rev() {
        let slot = depth - 1;
        let rhs_tid = match bindings[slot] {
            SsaRhs::Const(v) => pool.push_leaf(TermNode::ConstI64 { val: v }).unwrap(),
            SsaRhs::Sym(s) => pool.push_leaf(TermNode::ConstSym { sym: s }).unwrap(),
            SsaRhs::Neg(r0) => {
                let a0 = slot_to_bvar(pool, slot, r0);
                pool.push_op(DIALECT_SSA, OP_SSA_NEG, 0, &[a0]).unwrap()
            }
            SsaRhs::Add(r0, r1) => {
                let a0 = slot_to_bvar(pool, slot, r0);
                let a1 = slot_to_bvar(pool, slot, r1);
                pool.push_op(DIALECT_SSA, OP_SSA_ADD, 0, &[a0, a1]).unwrap()
            }
            SsaRhs::Sub(r0, r1) => {
                let a0 = slot_to_bvar(pool, slot, r0);
                let a1 = slot_to_bvar(pool, slot, r1);
                pool.push_op(DIALECT_SSA, OP_SSA_SUB, 0, &[a0, a1]).unwrap()
            }
            SsaRhs::Mul(r0, r1) => {
                let a0 = slot_to_bvar(pool, slot, r0);
                let a1 = slot_to_bvar(pool, slot, r1);
                pool.push_op(DIALECT_SSA, OP_SSA_MUL, 0, &[a0, a1]).unwrap()
            }
        };
        cur_body = pool
            .push_op(DIALECT_SSA, OP_SSA_LET, 2, &[rhs_tid, cur_body])
            .unwrap();
    }
    let ssa_id = cur_body;

    // Now build the translation-validation proof:
    // 1. Reduce every `OP_SSA_LET` via `BetaReduce` (unfolding the SSA registers back to a tree).
    let mut pb = ProofBuilder::new();
    let mut cur = ssa_id;
    let mut p_ssa_to_arith = pb.refl(ssa_id);
    while let TermNode::Op {
        dialect: DIALECT_SSA,
        op: OP_SSA_LET,
        bind_mask: 2,
        args_start,
        args_len: 2,
    } = pool.nodes[cur as usize]
    {
        let rhs_arg = pool.args[args_start as usize];
        let body = pool.args[(args_start as usize) + 1];
        let next = pool.subst_bvar(body, rhs_arg, 0, 0).unwrap();
        let bp = pb.beta_reduce(cur, next);
        p_ssa_to_arith = pb.trans(p_ssa_to_arith, bp);
        cur = next;
    }

    // 2. Rewrite `OP_SSA_RET` and all `OP_SSA_{ADD,SUB,MUL,NEG}` to `DIALECT_ARITH`!
    let (arith_reconstructed, p_ops) = rewrite_ssa_ops_to_arith_with_proof(pool, &mut pb, cur);
    assert_eq!(
        crate::term::terms_struct_eq(pool, arith_reconstructed, pool, arith_id),
        true
    );
    let p_ssa_eq_arith = pb.trans(p_ssa_to_arith, p_ops);
    let p_arith_eq_ssa = pb.symm(p_ssa_eq_arith);
    let proofs = pb.into_pool();

    let (pl, pr) = verify_proof(rules, pool, &proofs, p_arith_eq_ssa)?;
    debug_assert_eq!(pl, arith_reconstructed);
    debug_assert_eq!(pr, ssa_id);
    Ok((ssa_id, proofs, p_arith_eq_ssa))
}

fn rewrite_ssa_ops_to_arith_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
) -> (u32, u32) {
    match pool.nodes[id as usize] {
        TermNode::Op {
            dialect: DIALECT_SSA,
            op,
            bind_mask: 0,
            args_start,
            args_len,
        } => {
            if op == OP_SSA_RET && args_len == 1 {
                let inner = pool.args[args_start as usize];
                let (norm_inner, p_inner) = rewrite_ssa_ops_to_arith_with_proof(pool, pb, inner);
                let ssa_norm = pool
                    .push_op(DIALECT_SSA, OP_SSA_RET, 0, &[norm_inner])
                    .unwrap();
                let p_cong = pb.cong(DIALECT_SSA, OP_SSA_RET, 0, &[p_inner], id, ssa_norm);
                let p_ax = pb.axiom_inst(RULE_SSA_RET, &[(0, norm_inner)], ssa_norm, norm_inner);
                return (norm_inner, pb.trans(p_cong, p_ax));
            }
            let children: Vec<u32> = (0..args_len)
                .map(|k| pool.args[(args_start as usize) + (k as usize)])
                .collect();
            let mut norm_c = Vec::with_capacity(children.len());
            let mut sub_p = Vec::with_capacity(children.len());
            for &c in &children {
                let (nc, cp) = rewrite_ssa_ops_to_arith_with_proof(pool, pb, c);
                norm_c.push(nc);
                sub_p.push(cp);
            }
            let ssa_norm = pool.push_op(DIALECT_SSA, op, 0, &norm_c).unwrap();
            let p_cong = pb.cong(DIALECT_SSA, op, 0, &sub_p, id, ssa_norm);
            let (arith_op, rule_id, env): (u32, u32, Vec<(u32, u32)>) = match op {
                OP_SSA_ADD => (OP_ARITH_ADD, RULE_SSA_ADD, vec![(0, norm_c[0]), (1, norm_c[1])]),
                OP_SSA_SUB => (OP_ARITH_SUB, RULE_SSA_SUB, vec![(0, norm_c[0]), (1, norm_c[1])]),
                OP_SSA_MUL => (OP_ARITH_MUL, RULE_SSA_MUL, vec![(0, norm_c[0]), (1, norm_c[1])]),
                OP_SSA_NEG => (OP_ARITH_NEG, RULE_SSA_NEG, vec![(0, norm_c[0])]),
                _ => panic!("unexpected SSA op {}", op),
            };
            let arith_node = pool.push_op(DIALECT_ARITH, arith_op, 0, &norm_c).unwrap();
            let p_ax = pb.axiom_inst(rule_id, &env, ssa_norm, arith_node);
            (arith_node, pb.trans(p_cong, p_ax))
        }
        _ => (id, pb.refl(id)),
    }
}

/// Deterministic SSA register-machine interpreter for lowered `DIALECT_SSA` programs!
pub fn eval_ssa(pool: &TermPool, id: u32, sym_env: &HashMap<u32, i64>) -> Result<i64, String> {
    let mut regs: Vec<i64> = Vec::new();
    eval_ssa_rec(pool, id, sym_env, &mut regs)
}

fn eval_ssa_rec(
    pool: &TermPool,
    id: u32,
    sym_env: &HashMap<u32, i64>,
    regs: &mut Vec<i64>,
) -> Result<i64, String> {
    match pool.nodes[id as usize] {
        TermNode::ConstI64 { val } => Ok(val),
        TermNode::ConstSym { sym } => sym_env
            .get(&sym)
            .copied()
            .ok_or_else(|| format!("unbound symbol {}", sym)),
        TermNode::BVar { idx } => {
            let i = idx as usize;
            if i < regs.len() {
                Ok(regs[regs.len() - 1 - i])
            } else {
                Err(format!("unbound SSA register BVar({})", idx))
            }
        }
        TermNode::Op {
            dialect: DIALECT_SSA,
            op,
            bind_mask,
            args_start,
            args_len,
        } => match (op, bind_mask, args_len) {
            (OP_SSA_LET, 2, 2) => {
                let rhs = pool.args[args_start as usize];
                let body = pool.args[(args_start as usize) + 1];
                let v = eval_ssa_rec(pool, rhs, sym_env, regs)?;
                regs.push(v);
                let res = eval_ssa_rec(pool, body, sym_env, regs);
                regs.pop();
                res
            }
            (OP_SSA_RET, 0, 1) => {
                let inner = pool.args[args_start as usize];
                eval_ssa_rec(pool, inner, sym_env, regs)
            }
            (OP_SSA_NEG, 0, 1) => {
                let a = eval_ssa_rec(pool, pool.args[args_start as usize], sym_env, regs)?;
                Ok(-a)
            }
            (OP_SSA_ADD, 0, 2) => {
                let a = eval_ssa_rec(pool, pool.args[args_start as usize], sym_env, regs)?;
                let b = eval_ssa_rec(pool, pool.args[(args_start as usize) + 1], sym_env, regs)?;
                Ok(a + b)
            }
            (OP_SSA_SUB, 0, 2) => {
                let a = eval_ssa_rec(pool, pool.args[args_start as usize], sym_env, regs)?;
                let b = eval_ssa_rec(pool, pool.args[(args_start as usize) + 1], sym_env, regs)?;
                Ok(a - b)
            }
            (OP_SSA_MUL, 0, 2) => {
                let a = eval_ssa_rec(pool, pool.args[args_start as usize], sym_env, regs)?;
                let b = eval_ssa_rec(pool, pool.args[(args_start as usize) + 1], sym_env, regs)?;
                Ok(a * b)
            }
            _ => Err(format!("invalid SSA op ({}, {}, {})", op, bind_mask, args_len)),
        },
        _ => Err("non-SSA node encountered in eval_ssa".to_string()),
    }
}

/// Evaluates an `arith` expression with `sym_env`, useful for differential testing against `eval_ssa`.
pub fn eval_arith_env(pool: &TermPool, id: u32, sym_env: &HashMap<u32, i64>) -> Result<i64, String> {
    let mut p = pool.clone();
    let mut pb = ProofBuilder::new();
    let (norm, _) = eval_arith_with_proof(&mut p, &mut pb, id);
    match p.nodes[norm as usize] {
        TermNode::ConstI64 { val } => Ok(val),
        TermNode::ConstSym { sym } => sym_env
            .get(&sym)
            .copied()
            .ok_or_else(|| format!("unbound symbol {}", sym)),
        TermNode::Op {
            dialect: DIALECT_ARITH,
            op,
            args_start,
            args_len,
            ..
        } => match (op, args_len) {
            (OP_ARITH_NEG, 1) => Ok(-eval_arith_env(&p, p.args[args_start as usize], sym_env)?),
            (OP_ARITH_ADD, 2) => Ok(eval_arith_env(&p, p.args[args_start as usize], sym_env)?
                + eval_arith_env(&p, p.args[(args_start as usize) + 1], sym_env)?),
            (OP_ARITH_SUB, 2) => Ok(eval_arith_env(&p, p.args[args_start as usize], sym_env)?
                - eval_arith_env(&p, p.args[(args_start as usize) + 1], sym_env)?),
            (OP_ARITH_MUL, 2) => Ok(eval_arith_env(&p, p.args[args_start as usize], sym_env)?
                * eval_arith_env(&p, p.args[(args_start as usize) + 1], sym_env)?),
            _ => Err(format!("unsupported arith op {}", op)),
        },
        _ => Err("unexpected node in eval_arith_env".to_string()),
    }
}

// ============================================================================
// L4a: Capability-Checked Twizzler Region Execution (`DIALECT_CAP` -> `CapHeap`)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapVal {
    Int(i64),
    Cap(CapPtr),
    Mem,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapExecError {
    Cap(CapError),
    TypeMismatch(&'static str),
}

impl From<CapError> for CapExecError {
    fn from(e: CapError) -> Self {
        CapExecError::Cap(e)
    }
}

/// Evaluates a `DIALECT_CAP` + `DIALECT_ARITH` program over a Verus-verified `CapHeap`.
pub fn eval_cap_expr(
    pool: &TermPool,
    id: u32,
    heap: &mut CapHeap,
) -> Result<CapVal, CapExecError> {
    match pool.nodes[id as usize] {
        TermNode::ConstI64 { val } => Ok(CapVal::Int(val)),
        TermNode::ConstSym { .. } => Ok(CapVal::Mem),
        TermNode::Op {
            dialect: DIALECT_ARITH,
            op,
            bind_mask: 0,
            args_start,
            args_len,
        } => match (op, args_len) {
            (OP_ARITH_NEG, 1) => {
                let CapVal::Int(a) = eval_cap_expr(pool, pool.args[args_start as usize], heap)? else {
                    return Err(CapExecError::TypeMismatch("expected Int"));
                };
                Ok(CapVal::Int(-a))
            }
            (OP_ARITH_ADD, 2) | (OP_ARITH_SUB, 2) | (OP_ARITH_MUL, 2) => {
                let CapVal::Int(a) = eval_cap_expr(pool, pool.args[args_start as usize], heap)? else {
                    return Err(CapExecError::TypeMismatch("expected Int"));
                };
                let CapVal::Int(b) = eval_cap_expr(pool, pool.args[(args_start as usize) + 1], heap)? else {
                    return Err(CapExecError::TypeMismatch("expected Int"));
                };
                Ok(CapVal::Int(match op {
                    OP_ARITH_ADD => a + b,
                    OP_ARITH_SUB => a - b,
                    OP_ARITH_MUL => a * b,
                    _ => unreachable!(),
                }))
            }
            _ => Err(CapExecError::TypeMismatch("unsupported arith op")),
        },
        TermNode::Op {
            dialect: DIALECT_CAP,
            op,
            bind_mask: 0,
            args_start,
            args_len,
        } => {
            let arg = |k: usize| pool.args[(args_start as usize) + k];
            match (op, args_len) {
                (OP_CAP_PTR, 5) => {
                    let mut get_u32 = |k: usize| -> Result<u32, CapExecError> {
                        let CapVal::Int(v) = eval_cap_expr(pool, arg(k), heap)? else {
                            return Err(CapExecError::TypeMismatch("expected Int in cap_ptr"));
                        };
                        u32::try_from(v).map_err(|_| CapExecError::Cap(CapError::OutOfBounds))
                    };
                    Ok(CapVal::Cap(CapPtr {
                        obj_id: get_u32(0)?,
                        offset: get_u32(1)?,
                        span: get_u32(2)?,
                        perms: get_u32(3)?,
                        generation: get_u32(4)?,
                    }))
                }
                (OP_CAP_ATTEN, 4) => {
                    let CapVal::Cap(c) = eval_cap_expr(pool, arg(0), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Cap in atten"));
                    };
                    let CapVal::Int(so) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int sub_off"));
                    };
                    let CapVal::Int(ss) = eval_cap_expr(pool, arg(2), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int sub_span"));
                    };
                    let CapVal::Int(rp) = eval_cap_expr(pool, arg(3), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int req_perms"));
                    };
                    let so_u = u32::try_from(so).map_err(|_| CapError::OutOfBounds)?;
                    let ss_u = u32::try_from(ss).map_err(|_| CapError::OutOfBounds)?;
                    let rp_u = u32::try_from(rp).map_err(|_| CapError::PermissionDenied)?;
                    Ok(CapVal::Cap(attenuate(c, so_u, ss_u, rp_u)?))
                }
                (OP_CAP_ALLOC, 3) => {
                    let _mem = eval_cap_expr(pool, arg(0), heap)?;
                    let CapVal::Int(len) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int len"));
                    };
                    let CapVal::Int(init) = eval_cap_expr(pool, arg(2), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int init"));
                    };
                    let len_u = usize::try_from(len).map_err(|_| CapError::CapacityExceeded)?;
                    Ok(CapVal::Cap(heap.alloc_region(len_u, init as u64)?))
                }
                (OP_CAP_LOAD, 3) => {
                    let _mem = eval_cap_expr(pool, arg(0), heap)?;
                    let CapVal::Cap(c) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Cap in load"));
                    };
                    let CapVal::Int(idx) = eval_cap_expr(pool, arg(2), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int idx"));
                    };
                    let idx_u = u32::try_from(idx).map_err(|_| CapError::OutOfBounds)?;
                    let w = heap.cap_load(c, idx_u)?;
                    Ok(CapVal::Int(w as i64))
                }
                (OP_CAP_STORE, 4) => {
                    let _mem = eval_cap_expr(pool, arg(0), heap)?;
                    let CapVal::Cap(c) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Cap in store"));
                    };
                    let CapVal::Int(idx) = eval_cap_expr(pool, arg(2), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int idx"));
                    };
                    let CapVal::Int(val) = eval_cap_expr(pool, arg(3), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int val"));
                    };
                    let idx_u = u32::try_from(idx).map_err(|_| CapError::OutOfBounds)?;
                    heap.cap_store(c, idx_u, val as u64)?;
                    Ok(CapVal::Mem)
                }
                (OP_CAP_SCRUB, 2) => {
                    let _mem = eval_cap_expr(pool, arg(0), heap)?;
                    let CapVal::Cap(c) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Cap in scrub"));
                    };
                    heap.secure_scrub_region(c)?;
                    Ok(CapVal::Mem)
                }
                (OP_CAP_FOT_DEREF, 4) => {
                    let _mem = eval_cap_expr(pool, arg(0), heap)?;
                    let CapVal::Cap(c) = eval_cap_expr(pool, arg(1), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Cap in fot_deref"));
                    };
                    let CapVal::Int(slot) = eval_cap_expr(pool, arg(2), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int slot"));
                    };
                    let CapVal::Int(rp) = eval_cap_expr(pool, arg(3), heap)? else {
                        return Err(CapExecError::TypeMismatch("expected Int perms"));
                    };
                    let slot_u = u32::try_from(slot).map_err(|_| CapError::OutOfBounds)?;
                    let rp_u = u32::try_from(rp).map_err(|_| CapError::PermissionDenied)?;
                    Ok(CapVal::Cap(heap.deref_fot(c, slot_u, rp_u)?))
                }
                _ => Err(CapExecError::TypeMismatch("unsupported cap op")),
            }
        }
        _ => Err(CapExecError::TypeMismatch("unexpected node in eval_cap_expr")),
    }
}
