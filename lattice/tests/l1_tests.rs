use lattice::dialect::{
    beta_step_with_proof, build_starter_rulebook, eval_arith_with_proof, export_term_wire,
    hash_term_blake3, import_term_wire, tree_eval_with_proof, ProofBuilder, TermBuilder,
    RULE_ADD_COMM, RULE_ADD_ZERO_R,
};
use lattice::proof::{verify_proof, ProofError, ProofPool, ProofStep};
use lattice::store::LatticeStore;
use lattice::term::{terms_struct_eq, TermNode, TermPool};

#[test]
fn test_capture_avoiding_beta_reduction_and_proof() {
    let mut b = TermBuilder::new();
    // Term: (λx. (λy. x + y)) (BVar 0)
    // Inside outer λ (depth 0): `x` is BVar(0).
    // Inside inner λ (depth 1): `x` is BVar(1), `y` is BVar(0).
    // Argument `BVar(0)` is free relative to outer app!
    // Substituting BVar(0) for `x` inside `(λy. BVar(1) + BVar(0))` MUST shift arg `BVar(0)` to `BVar(1)`
    // so it does NOT get captured by `λy`!
    let bv0 = b.bvar(0);
    let bv1 = b.bvar(1);
    let inner_add = b.add(bv1, bv0);
    let inner_lam = b.lam(inner_add);
    let outer_lam = b.lam(inner_lam);
    let app = b.app(outer_lam, bv0);

    let mut pool = b.into_pool();
    let mut pb = ProofBuilder::new();
    let (out_id, step_id) = beta_step_with_proof(&mut pool, &mut pb, app).expect("beta step");
    let proofs = pb.into_pool();
    let rules = build_starter_rulebook();

    let (lhs, rhs) = verify_proof(&rules, &pool, &proofs, step_id).expect("verified beta");
    assert_eq!(lhs, app);
    assert_eq!(rhs, out_id);

    // Check expected result: λy. BVar(1) + BVar(0) (captured BVar(0) shifted to BVar(1)!)
    let mut exp = TermBuilder::new();
    let ebv0 = exp.bvar(0);
    let ebv1 = exp.bvar(1);
    let eadd = exp.add(ebv1, ebv0);
    let elam = exp.lam(eadd);
    let exp_pool = exp.into_pool();
    assert!(terms_struct_eq(&pool, out_id, &exp_pool, elam));
}

#[test]
fn test_arith_const_fold_and_algebraic_proof() {
    let mut b = TermBuilder::new();
    let sym_x = b.sym(42);
    let zero = b.i64(0);
    let one = b.i64(1);
    let two = b.i64(2);
    // lhs: (0 + x) + (1 + 2)
    let zx = b.add(zero, sym_x);
    let one_two = b.add(one, two);
    let lhs = b.add(zx, one_two);

    let mut pool = b.into_pool();
    let mut pb = ProofBuilder::new();

    // Step 1: 0 + x ≡ x + 0 (RULE_ADD_COMM), then x + 0 ≡ x (RULE_ADD_ZERO_R)
    let xz = pool
        .push_op(
            lattice::proof::DIALECT_ARITH,
            lattice::proof::OP_ARITH_ADD,
            0,
            &[sym_x, zero],
        )
        .unwrap();
    let p_comm = pb.axiom_inst(RULE_ADD_COMM, &[(0, zero), (1, sym_x)], zx, xz);
    let p_zero = pb.axiom_inst(RULE_ADD_ZERO_R, &[(0, sym_x)], xz, sym_x);
    let p_left = pb.trans(p_comm, p_zero);

    // Step 2: 1 + 2 ≡ 3 (ConstFold)
    let (three, p_right) = eval_arith_with_proof(&mut pool, &mut pb, one_two);

    // Step 3: Cong(Add, [p_left, p_right]) proves (0 + x) + (1 + 2) ≡ x + 3
    let rhs = pool
        .push_op(
            lattice::proof::DIALECT_ARITH,
            lattice::proof::OP_ARITH_ADD,
            0,
            &[sym_x, three],
        )
        .unwrap();
    let root = pb.cong(
        lattice::proof::DIALECT_ARITH,
        lattice::proof::OP_ARITH_ADD,
        0,
        &[p_left, p_right],
        lhs,
        rhs,
    );

    let proofs = pb.into_pool();
    let rules = build_starter_rulebook();
    let (pl, pr) = verify_proof(&rules, &pool, &proofs, root).expect("verified algebraic proof");
    assert_eq!(pl, lhs);
    assert_eq!(pr, rhs);
}

#[test]
fn test_tree_calculus_combinators_verified() {
    let mut b = TermBuilder::new();
    // Tree Calculus I = Δ (Δ Δ) (Δ Δ), K = Δ Δ
    // Evaluate (I @ (K @ 99 @ 7)) -> 99, with full Verus-verified proof!
    let i_comb = b.tree_i();
    let k_comb = b.tree_k();
    let c99 = b.i64(99);
    let c7 = b.i64(7);
    let k99 = b.tapp(k_comb, c99);
    let k99_7 = b.tapp(k99, c7);
    let prog = b.tapp(i_comb, k99_7);

    let mut pool = b.into_pool();
    let mut pb = ProofBuilder::new();
    let (norm, root) = tree_eval_with_proof(&mut pool, &mut pb, prog, 32);
    let proofs = pb.into_pool();
    let rules = build_starter_rulebook();

    let (pl, pr) = verify_proof(&rules, &pool, &proofs, root).expect("verified tree calculus");
    assert_eq!(pl, prog);
    assert_eq!(pr, norm);
    assert_eq!(pool.nodes[norm as usize], TermNode::ConstI64 { val: 99 });

    // Also test Tree Calculus Rule 3 (reflection): Δ (Δ w x) y z -> (z w) x
    let mut b2 = TermBuilder::new();
    let d = b2.delta();
    let w = b2.i64(11);
    let x = b2.i64(22);
    let y = b2.i64(33);
    let z = b2.tree_k();
    let dw = b2.tapp(d, w);
    let fork = b2.tapp(dw, x);
    let df = b2.tapp(d, fork);
    let dfy = b2.tapp(df, y);
    let refl_prog = b2.tapp(dfy, z);
    // (z @ w) @ x = ((Δ Δ) @ 11) @ 22 -> 11!
    let mut pool2 = b2.into_pool();
    let mut pb2 = ProofBuilder::new();
    let (norm2, root2) = tree_eval_with_proof(&mut pool2, &mut pb2, refl_prog, 32);
    let proofs2 = pb2.into_pool();
    let (pl2, pr2) = verify_proof(&rules, &pool2, &proofs2, root2).expect("verified rule 3");
    assert_eq!(pl2, refl_prog);
    assert_eq!(pr2, norm2);
    assert_eq!(pool2.nodes[norm2 as usize], TermNode::ConstI64 { val: 11 });
}

#[test]
fn test_proof_verifier_rejects_forgeries() {
    let mut b = TermBuilder::new();
    let c1 = b.i64(1);
    let c2 = b.i64(2);
    let sum = b.add(c1, c2);
    let wrong = b.i64(4);
    let pool = b.into_pool();
    let rules = build_starter_rulebook();

    // Forged constant fold: 1 + 2 = 4
    let mut pb = ProofBuilder::new();
    let forged_fold = pb.const_fold(sum, wrong);
    assert_eq!(
        verify_proof(&rules, &pool, &pb.into_pool(), forged_fold),
        Err(ProofError::ConstFoldMismatch)
    );

    // Cyclic step: Symm(0) at step 0
    let bad_pool = ProofPool {
        steps: vec![ProofStep::Symm { sub: 0 }],
        sub_steps: vec![],
        env_args: vec![],
    };
    assert_eq!(
        verify_proof(&rules, &pool, &bad_pool, 0),
        Err(ProofError::CycleOrOrderViolation)
    );

    // Forged axiom instantiation with inconsistent metavariable binding (x - y != 0)
    let mut b2 = TermBuilder::new();
    let x = b2.i64(5);
    let y = b2.i64(6);
    let sub_xy = b2.sub(x, y);
    let zero = b2.i64(0);
    let p2 = b2.into_pool();
    let mut pb2 = ProofBuilder::new();
    let bad_ax = pb2.axiom_inst(lattice::dialect::RULE_SUB_SELF, &[(0, x)], sub_xy, zero);
    assert_eq!(
        verify_proof(&rules, &p2, &pb2.into_pool(), bad_ax),
        Err(ProofError::AxiomMismatch)
    );
}

#[test]
fn test_strata_merkle_wire_and_slate_lattice_store() {
    // Build the same term in two different node orders; BLAKE3 hash must be identical!
    let mut b1 = TermBuilder::new();
    let x1 = b1.sym(7);
    let n1 = b1.i64(10);
    let a1 = b1.add(x1, n1);
    let l1 = b1.lam(a1);
    let p1 = b1.into_pool();

    let mut b2 = TermBuilder::new();
    let junk = b2.i64(999);
    let _ = junk;
    let n2 = b2.i64(10);
    let x2 = b2.sym(7);
    let a2 = b2.add(x2, n2);
    let l2 = b2.lam(a2);
    let p2 = b2.into_pool();

    let h1 = hash_term_blake3(&p1, l1).unwrap();
    let h2 = hash_term_blake3(&p2, l2).unwrap();
    assert_eq!(h1, h2);

    // Roundtrip through STRATA01 wire format
    let (wh, bytes) = export_term_wire(&p1, l1).unwrap();
    assert_eq!(wh, h1);
    let mut decoded_pool = TermPool::new();
    let (dh, did) = import_term_wire(&bytes, &mut decoded_pool).unwrap();
    assert_eq!(dh, h1);
    assert!(terms_struct_eq(&p1, l1, &decoded_pool, did));

    // Persist term + verified proof in SlateDb-backed LatticeStore
    let mut store = LatticeStore::open_in_memory().unwrap();
    let mut b3 = TermBuilder::new();
    let c3 = b3.i64(3);
    let c4 = b3.i64(4);
    let lhs = b3.mul(c3, c4);
    let mut p3 = b3.into_pool();
    let mut pb3 = ProofBuilder::new();
    let (rhs, proof_root) = eval_arith_with_proof(&mut p3, &mut pb3, lhs);
    let proofs = pb3.into_pool();
    let rules = build_starter_rulebook();

    let (lhs_h, rhs_h) = store
        .put_verified_proof(&rules, &p3, &proofs, proof_root)
        .unwrap();
    let eqs = store.query_proved_eq(&lhs_h).unwrap();
    assert_eq!(eqs, vec![rhs_h]);

    let mut loaded_pool = TermPool::new();
    let loaded_rhs = store.get_term(&rhs_h, &mut loaded_pool).unwrap();
    assert!(terms_struct_eq(&p3, rhs, &loaded_pool, loaded_rhs));
}
