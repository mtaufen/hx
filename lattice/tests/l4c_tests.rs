use lattice::dialect::{
    build_starter_rulebook, comb_to_triage_term, mint_pf_witness, triage_eval_with_proof,
    triage_term_to_comb, ProofBuilder, TermBuilder, VerifiedRuleBook,
};
use lattice::egraph::EGraph;
use lattice::lower::verify_jet_universal;
use lattice::ontology::{
    check_pf_guard, infer_concrete, is_concrete, pf_type, sg_type, tp_apply_core,
};
use lattice::proof::{verify_proof, ProofError};
use lattice::tree_core::{
    comb_app, comb_appr, comb_i, comb_k, comb_k1, comb_label, comb_s2, comb_tagged, comb_triage,
    label_of, run_tree, tag_of, Comb,
};

#[test]
fn l4c_big_step_cbv_five_rules_and_s_order() {
    let lf = Comb::Lf;
    let x = Comb::Sm(Box::new(Comb::Lf)); // K
    let y = Comb::Sm(Box::new(Comb::Sm(Box::new(Comb::Lf))));
    let z = Comb::Fk(Box::new(Comb::Lf), Box::new(Comb::Lf));

    // Rule 0a/0b: Lf @ v -> Sm(v), Sm(v1) @ v2 -> Fk(v1, v2)
    assert_eq!(run_tree(16, &comb_app(lf.clone(), z.clone())), Some(Comb::Sm(Box::new(z.clone()))));
    assert_eq!(
        run_tree(16, &comb_app(Comb::Sm(Box::new(x.clone())), z.clone())),
        Some(Comb::Fk(Box::new(x.clone()), Box::new(z.clone())))
    );

    // Rule 1 (K): K1(y) @ z = Fk(Lf, y) @ z -> y
    assert_eq!(run_tree(16, &comb_app(comb_k1(y.clone()), z.clone())), Some(y.clone()));

    // Rule 2 (S — CRITICAL Bader / Jay 2026 order):
    // S2(g, f) @ z = Fk(Sm(g), f) @ z -> (g @ z) @ (f @ z), NOT (f @ z) @ (g @ z)!
    // Pick g = K1(K) (returns K), f = K1(Lf) (returns Lf):
    //   (g @ z) @ (f @ z) = K @ Lf = Sm(Lf) @ Lf = Fk(Lf, Lf).
    //   Whereas swapped (f @ z) @ (g @ z) = Lf @ K = Sm(K) != Fk(Lf, Lf)!
    let g = comb_k1(comb_k());
    let f = comb_k1(Comb::Lf);
    let s_res = run_tree(32, &comb_app(comb_s2(g, f), z.clone())).unwrap();
    assert_eq!(s_res, Comb::Fk(Box::new(Comb::Lf), Box::new(Comb::Lf)));

    // I @ z -> z
    assert_eq!(run_tree(32, &comb_app(comb_i(), z.clone())), Some(z.clone()));

    // Rules 3a/3b/3c: triage[f0, f1, f2] on Lf, Sm(u), Fk(u, v)
    let f0 = y.clone();
    let f1 = comb_i();
    let f2 = comb_k();
    let tr = comb_triage(f0.clone(), f1, f2);
    assert_eq!(run_tree(32, &comb_app(tr.clone(), Comb::Lf)), Some(f0));
    assert_eq!(
        run_tree(32, &comb_app(tr.clone(), Comb::Sm(Box::new(z.clone())))),
        Some(z.clone())
    );
    assert_eq!(
        run_tree(
            32,
            &comb_app(tr, Comb::Fk(Box::new(x.clone()), Box::new(y.clone())))
        ),
        Some(x)
    );
}

#[test]
fn l4c_label_transparency_tag_erasure_and_ontology_typing() {
    let name = Comb::Fk(Box::new(Comb::Lf), Box::new(Comb::Sm(Box::new(Comb::Lf))));
    let lbl = comb_label(name.clone());
    assert_eq!(label_of(&lbl), Some(name.clone()));

    // Bare labels are NOT concrete and cannot be self-typed
    assert!(!is_concrete(&lbl));
    assert_eq!(infer_concrete(&lbl), None);

    // label[n] @ u ==> u for any u
    let u = Comb::Fk(Box::new(Comb::Sm(Box::new(Comb::Lf))), Box::new(Comb::Lf));
    assert_eq!(run_tree(16, &comb_app(lbl, u.clone())), Some(u.clone()));

    // Tag-erasure soundness: tagged[c, n] @ u == c @ u
    let c = comb_i();
    let tagged_c = comb_tagged(c.clone(), name.clone());
    assert_eq!(tag_of(&tagged_c), Some((c.clone(), name)));
    assert!(!is_concrete(&tagged_c));
    let v_tagged = run_tree(32, &comb_app(tagged_c, u.clone())).unwrap();
    let v_erased = run_tree(32, &comb_app(c.clone(), u.clone())).unwrap();
    assert_eq!(v_tagged, v_erased);
    assert_eq!(v_erased, u);

    // Concrete trees are self-typed and tp_apply_core matches big-step evaluation!
    assert!(is_concrete(&c));
    assert_eq!(infer_concrete(&c), Some(c.clone()));
    assert!(is_concrete(&u));
    assert_eq!(tp_apply_core(32, &c, &u), Some(u.clone()));

    // tp_apply_core on K1(u) # Lf == u, and bare label refuses in core ontology
    assert_eq!(tp_apply_core(16, &comb_k1(u.clone()), &Comb::Lf), Some(u));
    assert_eq!(tp_apply_core(16, &comb_label(Comb::Lf), &Comb::Lf), None);
}

#[test]
fn l4c_comb_term_pool_bridge_and_differential_cbv_vs_small_step() {
    // Verify Comb <-> TermPool roundtrip and differential parity between
    // Verus-verified big-step CBV `run_tree` and proof-producing `triage_eval_with_proof`!
    let c_k = comb_k();
    let c_i = comb_i();
    let c_val = Comb::Fk(Box::new(Comb::Lf), Box::new(Comb::Sm(Box::new(Comb::Lf))));

    let mut pool = lattice::TermPool::new();
    let tk = comb_to_triage_term(&mut pool, &c_k).unwrap();
    let ti = comb_to_triage_term(&mut pool, &c_i).unwrap();
    let tv = comb_to_triage_term(&mut pool, &c_val).unwrap();
    assert_eq!(triage_term_to_comb(&pool, tk), Some(c_k.clone()));
    assert_eq!(triage_term_to_comb(&pool, ti), Some(c_i.clone()));
    assert_eq!(triage_term_to_comb(&pool, tv), Some(c_val.clone()));

    // Evaluate ((K @ val) @ I) in both big-step CBV `run_tree` and small-step `triage_eval_with_proof`
    let cbv_expr = comb_appr(comb_app(c_k, c_val.clone()), c_i);
    let cbv_nf = run_tree(32, &cbv_expr).unwrap();

    let kv = pool
        .push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[tk, tv])
        .unwrap();
    let kvi = pool
        .push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[kv, ti])
        .unwrap();
    let mut pb = ProofBuilder::new();
    let (ss_nf, pr) = triage_eval_with_proof(&mut pool, &mut pb, kvi, 64);
    let rules = VerifiedRuleBook::new_pure();
    verify_proof(rules.as_rulebook(), &pool, &pb.into_pool(), pr).unwrap();
    let ss_comb = triage_term_to_comb(&pool, ss_nf).unwrap();
    assert_eq!(cbv_nf, ss_comb);
    assert_eq!(cbv_nf, c_val);
}

#[test]
fn l4c_verified_rulebook_pf_witness_and_universal_jet() {
    // 1. Axiom vs Derived Theorem separation in VerifiedRuleBook:
    //    Prove `((x + 0) + 0) ≡ x` from starter axioms, admit it as a derived theorem,
    //    and reject a forged theorem `x + 0 ≡ 999`!
    let mut vrb = VerifiedRuleBook::from_trusted_axioms(build_starter_rulebook());
    let base_axioms = vrb.axiom_count();
    assert_eq!(vrb.theorem_count(), 0);

    let mut b = TermBuilder::new();
    let x = b.sym(1);
    let zero = b.i64(0);
    let x0 = b.add(x, zero);
    let x00 = b.add(x0, zero);
    let bad999 = b.i64(999);
    let pool = b.into_pool();

    let mut eg = EGraph::new();
    let ln = eg.add_term(&pool, x00);
    let rn = eg.add_term(&pool, x);
    let (proofs, root) = eg
        .prove_equiv(vrb.as_rulebook(), ln, rn, 6)
        .unwrap()
        .expect("prove (x+0)+0 == x");

    let thm = vrb
        .admit_derived_theorem("add_zero_twice", &eg.pool, &proofs, root)
        .expect("admit derived theorem");
    assert_eq!(vrb.axiom_count(), base_axioms);
    assert_eq!(vrb.theorem_count(), 1);
    assert_eq!(thm.name, "add_zero_twice");

    // Verify the newly admitted derived theorem can be instantiated in 1 step!
    let mut pb_use = ProofBuilder::new();
    let p_use = pb_use.axiom_inst(thm.rule_id, &[], x00, x);
    let (ul, ur) = verify_proof(vrb.as_rulebook(), &pool, &pb_use.into_pool(), p_use).unwrap();
    assert_eq!((ul, ur), (x00, x));

    // Reject forged theorem (ConstFold claiming (x+0)+0 == 999)
    let mut pb_bad = ProofBuilder::new();
    let bad_root = pb_bad.const_fold(x00, bad999);
    let err = vrb
        .admit_derived_theorem("forged", &pool, &pb_bad.into_pool(), bad_root)
        .unwrap_err();
    assert_eq!(err, ProofError::ConstFoldMismatch);
    assert_eq!(vrb.theorem_count(), 1);

    // 2. Mint first-class `Pf[J]` witness via verify_proof native jet & check_pf_guard
    let witness = mint_pf_witness(vrb.as_rulebook(), &eg.pool, &proofs, root).unwrap();
    assert_eq!(witness.pf_ty, pf_type(witness.judgment.clone()));
    let sg_ty = sg_type(witness.cert_comb.clone());
    assert_eq!(
        check_pf_guard(&sg_ty, &witness.judgment, true),
        Some(witness.cert_comb.clone())
    );
    assert_eq!(check_pf_guard(&sg_ty, &witness.judgment, false), None);

    // 3. Universal jet verification (no sample args required!)
    let mut jb = TermBuilder::new();
    let bv0 = jb.bvar(0);
    let c99 = jb.i64(99);
    let pr_x = jb.pair(bv0, c99);
    let fst_pr = jb.fst(pr_x);
    let lhs_lam = jb.lam(fst_pr);
    let rhs_lam = jb.lam(bv0);
    let jpool = jb.into_pool();

    let (_jeg, _jproofs, _jroot, jwitness) =
        verify_jet_universal(&jpool, vrb.as_rulebook(), lhs_lam, rhs_lam)
            .expect("universal jet proof for lam(x). fst(pair(x, 99)) == lam(x). x");
    assert_eq!(jwitness.pf_ty, pf_type(jwitness.judgment));
}
