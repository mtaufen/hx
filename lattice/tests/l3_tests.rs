use std::collections::HashMap;

use lattice::dialect::{build_starter_rulebook, tree_eval_with_proof, ProofBuilder, TermBuilder};
use lattice::egraph::EGraph;
use lattice::lower::{
    eval_arith_env, eval_ssa, lower_and_prove_core_app_equiv, lower_arith_to_ssa_with_proof,
};
use lattice::proof::verify_proof;
use lattice::store::LatticeStore;
use lattice::term::{terms_struct_eq, TermNode};

#[test]
fn test_tree_calculus_s_combinator_verified() {
    // Verify `(((S x) y) z) ≡ (x z) (y z)` purely from Δ (`TreeReduce`) steps!
    let mut b = TermBuilder::new();
    let s = b.tree_s();
    let x = b.sym(1);
    let y = b.sym(2);
    let z = b.sym(3);
    let sx = b.tapp(s, x);
    let sxy = b.tapp(sx, y);
    let sxyz = b.tapp(sxy, z);
    let xz = b.tapp(x, z);
    let yz = b.tapp(y, z);
    let expected = b.tapp(xz, yz);
    let mut pool = b.into_pool();

    let mut pb = ProofBuilder::new();
    let (nf, p) = tree_eval_with_proof(&mut pool, &mut pb, sxyz, 32);
    let proofs = pb.into_pool();
    let rules = build_starter_rulebook();
    verify_proof(&rules, &pool, &proofs, p).expect("S combinator reduction verified");
    assert!(terms_struct_eq(&pool, nf, &pool, expected));
}

#[test]
fn test_lower_core_lambda_to_tree_calculus_with_proof() {
    // Compile `λx. λy. y` (Church false / second projection) and `λx. x` to pure Δ combinators
    // and prove `(core_lam @ arg) ≡ (tree_comb @ arg)` via `verify_proof`!
    let mut b = TermBuilder::new();
    let id_lam = {
        let bv0 = b.bvar(0);
        b.lam(bv0)
    };
    let const_second_lam = {
        let bv0 = b.bvar(0);
        let inner = b.lam(bv0);
        b.lam(inner)
    };
    let arg_a = b.i64(42);
    let arg_b = b.i64(99);
    let mut pool = b.into_pool();
    let rules = build_starter_rulebook();

    // 1. Identity combinator: (λx. x) 42 ≡ (I @ 42) ≡ 42
    let (_tc1, nf1, proofs1, p1) =
        lower_and_prove_core_app_equiv(&rules, &mut pool, id_lam, &[arg_a], 32)
            .expect("core->tree identity proof");
    assert_eq!(pool.nodes[nf1 as usize], TermNode::ConstI64 { val: 42 });
    verify_proof(&rules, &pool, &proofs1, p1).unwrap();

    // 2. Second projection: ((λx. λy. y) 42 99) ≡ ((tree_comb @ 42) @ 99) ≡ 99
    let (_tc2, nf2, proofs2, p2) =
        lower_and_prove_core_app_equiv(&rules, &mut pool, const_second_lam, &[arg_a, arg_b], 64)
            .expect("core->tree const_second proof");
    verify_proof(&rules, &pool, &proofs2, p2).unwrap();
    assert_eq!(pool.nodes[nf2 as usize], TermNode::ConstI64 { val: 99 });

    // 3. First projection (Church true / K): ((λx. λy. x) 42 99) ≡ ((tree_comb @ 42) @ 99) ≡ 42
    let mut b2 = TermBuilder::from_pool(pool);
    let bv1 = b2.bvar(1);
    let inner_k = b2.lam(bv1);
    let const_first_lam = b2.lam(inner_k);
    let mut pool2 = b2.into_pool();
    let (_tc3, nf3, proofs3, p3) =
        lower_and_prove_core_app_equiv(&rules, &mut pool2, const_first_lam, &[arg_a, arg_b], 128)
            .expect("core->tree const_first proof");
    verify_proof(&rules, &pool2, &proofs3, p3).unwrap();
    assert_eq!(pool2.nodes[nf3 as usize], TermNode::ConstI64 { val: 42 });
}

#[test]
fn test_end_to_end_egraph_opt_then_ssa_lowering_with_verified_proof_and_slate_store() {
    // Full L1 -> L2 -> L3 compiler pipeline!
    // Source Arith: ((x + 0) * 1) + ((y - y) + (2 * (3 + 4)))
    //   1. E-Graph (L2) saturates & simplifies -> `x + 14` with verified proof P1
    //   2. Lowerer (L3) lowers `x + 14` -> flat SSA `let r0 = x in let r1 = 14 in let r2 = r0 + r1 in ret(r2)` with verified proof P2
    //   3. Combine Trans(P1, P2) -> ONE verified proof `(src_arith ≡ ssa_ir)` checked by Verus `verify_proof`
    //   4. Execute `eval_ssa` and assert exact equality with `eval_arith_env`
    //   5. Store source, SSA IR, and verified proof in `LatticeStore` (`slate::SlateDb`)!
    let mut b = TermBuilder::new();
    let x = b.sym(1);
    let y = b.sym(2);
    let zero = b.i64(0);
    let one = b.i64(1);
    let two = b.i64(2);
    let three = b.i64(3);
    let four = b.i64(4);
    let x0 = b.add(x, zero);
    let x0_1 = b.mul(x0, one);
    let yy = b.sub(y, y);
    let c34 = b.add(three, four);
    let c234 = b.mul(two, c34);
    let right = b.add(yy, c234);
    let src_expr = b.add(x0_1, right);
    let src_pool = b.into_pool();

    let rules = build_starter_rulebook();
    let mut eg = EGraph::new();
    let root_nid = eg.add_term(&src_pool, src_expr);
    let src_tid = eg.enodes[root_nid as usize].term_id;

    let (opt_tid, opt_proofs, p_opt) = eg
        .simplify_and_verify(&rules, root_nid, 4)
        .expect("L2 egraph opt");

    // Lower `opt_tid` to flat SSA IR in `eg.pool`!
    let (ssa_tid, ssa_proofs, p_ssa) =
        lower_arith_to_ssa_with_proof(&rules, &mut eg.pool, opt_tid).expect("L3 SSA lowering");

    // Stitch `P1: src_tid ≡ opt_tid` and `P2: opt_tid ≡ ssa_tid` into one unified verified proof!
    let mut pb = ProofBuilder::new();
    let mut map1 = Vec::new();
    for s in &opt_proofs.steps {
        let base_sub = pb.proofs.sub_steps.len() as u32;
        let base_env = pb.proofs.env_args.len() as u32;
        let mapped = match *s {
            lattice::proof::ProofStep::Refl { term } => pb.refl(term),
            lattice::proof::ProofStep::Symm { sub } => pb.symm(map1[sub as usize]),
            lattice::proof::ProofStep::Trans { left, right } => {
                pb.trans(map1[left as usize], map1[right as usize])
            }
            lattice::proof::ProofStep::Cong {
                dialect,
                op,
                bind_mask,
                steps_start,
                steps_len,
                lhs_op,
                rhs_op,
            } => {
                let subs: Vec<u32> = (0..steps_len)
                    .map(|k| map1[opt_proofs.sub_steps[(steps_start + k) as usize] as usize])
                    .collect();
                pb.cong(dialect, op, bind_mask, &subs, lhs_op, rhs_op)
            }
            lattice::proof::ProofStep::AxiomInst {
                rule_id,
                env_start,
                env_len,
                lhs_id,
                rhs_id,
            } => {
                let env: Vec<(u32, u32)> = (0..env_len)
                    .map(|k| opt_proofs.env_args[(env_start + k) as usize])
                    .collect();
                pb.axiom_inst(rule_id, &env, lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::BetaReduce { lam_app, out_id } => {
                pb.beta_reduce(lam_app, out_id)
            }
            lattice::proof::ProofStep::ConstFold { lhs_id, rhs_id } => {
                pb.const_fold(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::TreeReduce { lhs_id, rhs_id } => {
                pb.tree_reduce(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::CapReduce { lhs_id, rhs_id } => {
                pb.cap_reduce(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::TriageReduce { lhs_id, rhs_id } => {
                pb.triage_reduce(lhs_id, rhs_id)
            }
        };
        let _ = (base_sub, base_env);
        map1.push(mapped);
    }
    let mut map2 = Vec::new();
    for s in &ssa_proofs.steps {
        let mapped = match *s {
            lattice::proof::ProofStep::Refl { term } => pb.refl(term),
            lattice::proof::ProofStep::Symm { sub } => pb.symm(map2[sub as usize]),
            lattice::proof::ProofStep::Trans { left, right } => {
                pb.trans(map2[left as usize], map2[right as usize])
            }
            lattice::proof::ProofStep::Cong {
                dialect,
                op,
                bind_mask,
                steps_start,
                steps_len,
                lhs_op,
                rhs_op,
            } => {
                let subs: Vec<u32> = (0..steps_len)
                    .map(|k| map2[ssa_proofs.sub_steps[(steps_start + k) as usize] as usize])
                    .collect();
                pb.cong(dialect, op, bind_mask, &subs, lhs_op, rhs_op)
            }
            lattice::proof::ProofStep::AxiomInst {
                rule_id,
                env_start,
                env_len,
                lhs_id,
                rhs_id,
            } => {
                let env: Vec<(u32, u32)> = (0..env_len)
                    .map(|k| ssa_proofs.env_args[(env_start + k) as usize])
                    .collect();
                pb.axiom_inst(rule_id, &env, lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::BetaReduce { lam_app, out_id } => {
                pb.beta_reduce(lam_app, out_id)
            }
            lattice::proof::ProofStep::ConstFold { lhs_id, rhs_id } => {
                pb.const_fold(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::TreeReduce { lhs_id, rhs_id } => {
                pb.tree_reduce(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::CapReduce { lhs_id, rhs_id } => {
                pb.cap_reduce(lhs_id, rhs_id)
            }
            lattice::proof::ProofStep::TriageReduce { lhs_id, rhs_id } => {
                pb.triage_reduce(lhs_id, rhs_id)
            }
        };
        map2.push(mapped);
    }
    let unified_p = pb.trans(map1[p_opt as usize], map2[p_ssa as usize]);
    let unified_proofs = pb.into_pool();

    let (vl, vr) = verify_proof(&rules, &eg.pool, &unified_proofs, unified_p)
        .expect("end-to-end src ≡ ssa proof verified");
    assert_eq!(vl, src_tid);
    assert_eq!(vr, ssa_tid);

    // Differential execution check: `eval_ssa` == `eval_arith_env` across multiple environments!
    for xv in [-100, -1, 0, 7, 1000] {
        for yv in [-5, 42, 999] {
            let mut env = HashMap::new();
            env.insert(1, xv);
            env.insert(2, yv);
            let a_val = eval_arith_env(&eg.pool, src_tid, &env).unwrap();
            let s_val = eval_ssa(&eg.pool, ssa_tid, &env).unwrap();
            assert_eq!(a_val, xv + 14);
            assert_eq!(s_val, a_val);
        }
    }

    // Persist verified end-to-end compilation theorem in `LatticeStore` (`slate::SlateDb`)!
    let mut store = LatticeStore::open_in_memory().unwrap();
    let (h_src, h_ssa) = store
        .put_verified_proof(&rules, &eg.pool, &unified_proofs, unified_p)
        .unwrap();
    let eqs = store.query_proved_eq(&h_src).unwrap();
    assert_eq!(eqs, vec![h_ssa]);
}
