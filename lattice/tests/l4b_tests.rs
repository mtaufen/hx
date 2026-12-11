use lattice::dialect::{triage_eval_with_proof, ProofBuilder, TermBuilder};
use lattice::egraph::EGraph;
use lattice::lower::{denote_core_to_triage, verify_jet_against_triage};
use lattice::proof::{verify_proof, ProofError, RuleBook};
use lattice::syntax::{hex_digest, EvalOutput, LatticeSession};
use lattice::term::terms_struct_eq;
use lattice::{TermNode, TermPool};

#[test]
fn l4b_triage_five_rules_and_egraph_verified() {
    let mut b = TermBuilder::new();
    let d = b.nabla();
    let w = b.i64(10);
    let x = b.i64(20);
    let y = b.i64(30);
    let z = b.i64(40);

    // Rule 1: ((▽ ▽) y) z -> y
    let k = b.triage_k();
    let ky = b.napp(k, y);
    let r1_lhs = b.napp(ky, z);

    // Rule 2: ((▽ (▽ x)) y) z -> (y z) (x z)
    let dx = b.napp(d, x);
    let ddx = b.napp(d, dx);
    let ddxy = b.napp(ddx, y);
    let r2_lhs = b.napp(ddxy, z);
    let yz = b.napp(y, z);
    let xz = b.napp(x, z);
    let r2_rhs = b.napp(yz, xz);

    // Rule 3a: triage w x y ▽ -> w
    let r3a_lhs = b.triage(w, x, y, d);

    // Rule 3b: triage w x y (▽ 7) -> x 7
    let seven = b.i64(7);
    let stem = b.napp(d, seven);
    let r3b_lhs = b.triage(w, x, y, stem);
    let r3b_rhs = b.napp(x, seven);

    // Rule 3c: triage w x y ((▽ 7) 8) -> (y 7) 8
    let eight = b.i64(8);
    let d7 = b.napp(d, seven);
    let fork = b.napp(d7, eight);
    let r3c_lhs = b.triage(w, x, y, fork);
    let y7 = b.napp(y, seven);
    let r3c_rhs = b.napp(y7, eight);

    // Triage fst/snd combinators on Fork(7, 8)
    let fst_c = b.triage_fst_comb();
    let snd_c = b.triage_snd_comb();
    let fst_fork = b.napp(fst_c, fork);
    let snd_fork = b.napp(snd_c, fork);

    // Triage S K K ▽ -> ▽
    let s = b.triage_s();
    let sk = b.napp(s, k);
    let skk = b.napp(sk, k);
    let skk_d = b.napp(skk, d);

    let mut pool = b.into_pool();
    let rules = RuleBook {
        pats: TermPool::new(),
        rules: Vec::new(),
    };

    for (lhs, expected) in [
        (r1_lhs, y),
        (r2_lhs, r2_rhs),
        (r3a_lhs, w),
        (r3b_lhs, r3b_rhs),
        (r3c_lhs, r3c_rhs),
        (fst_fork, seven),
        (snd_fork, eight),
        (skk_d, d),
    ] {
        let mut pb = ProofBuilder::new();
        let (nf, proof_id) = triage_eval_with_proof(&mut pool, &mut pb, lhs, 128);
        let proofs = pb.into_pool();
        let (pl, pr) = verify_proof(&rules, &pool, &proofs, proof_id).unwrap();
        assert_eq!(pl, lhs);
        assert_eq!(pr, nf);
        assert!(terms_struct_eq(&pool, nf, &pool, expected));

        // E-graph must also saturate Triage rules and produce a verified proof
        let mut eg = EGraph::new();
        let l_nid = eg.add_term(&pool, lhs);
        let r_nid = eg.add_term(&pool, expected);
        let res = eg.prove_equiv(&rules, l_nid, r_nid, 12).unwrap();
        assert!(res.is_some(), "e-graph failed to prove triage equivalence");
    }

    // Negative check: forged TriageReduce step (Rule 3a claiming w -> x) must fail
    let mut pb_bad = ProofBuilder::new();
    let bad_p = pb_bad.triage_reduce(r3a_lhs, x);
    let bad_pool = pb_bad.into_pool();
    assert_eq!(
        verify_proof(&rules, &pool, &bad_pool, bad_p),
        Err(ProofError::TriageReduceMismatch)
    );
}

#[test]
fn l4b_hygienic_macros_and_sets_of_scopes() {
    let mut sess = LatticeSession::new().unwrap();
    let outs = sess
        .eval_program(
            "
            ; Hygienic macro: binds inner `x = 10`, must NOT capture caller's `x`!
            (defmacro bind-x (body) (let (x 10) (+ x body)))
            (def prog (let (x 100) (bind-x (+ x 1))))
            ",
        )
        .unwrap();
    assert_eq!(outs.len(), 2);
    let EvalOutput::Def { name, hash } = &outs[1] else {
        panic!("expected Def");
    };
    assert_eq!(name, "prog");
    let (_, prog_tid) = sess.store.resolve_name("prog", &mut sess.pool).unwrap().unwrap();
    assert_eq!(sess.store.find_term_eid(hash).unwrap().is_some(), true);

    // Outer let(100, let(10, 10 + (BVar(1) + 1))):
    // Notice inner `(+ x body)` expanded to `(+ x_macro (+ x_caller 1))`.
    // In de Bruijn indices under two lets, `x_macro` is BVar(0) and `x_caller` is BVar(1)!
    let TermNode::Op { args_start, .. } = sess.pool.nodes[prog_tid as usize] else {
        panic!("expected outer let");
    };
    let inner_let = sess.pool.args[args_start as usize + 1];
    let TermNode::Op { args_start: is2, .. } = sess.pool.nodes[inner_let as usize] else {
        panic!("expected inner let");
    };
    let add_outer = sess.pool.args[is2 as usize + 1];
    let TermNode::Op { args_start: as1, .. } = sess.pool.nodes[add_outer as usize] else {
        panic!("expected +");
    };
    let x_macro_ref = sess.pool.args[as1 as usize];
    let body_arg = sess.pool.args[as1 as usize + 1];
    assert_eq!(sess.pool.nodes[x_macro_ref as usize], TermNode::BVar { idx: 0 });
    let TermNode::Op { args_start: as2, .. } = sess.pool.nodes[body_arg as usize] else {
        panic!("expected inner +");
    };
    let x_caller_ref = sess.pool.args[as2 as usize];
    // Crucial hygiene check: caller's `x` resolved to BVar(1) (100), NOT BVar(0) (10)!
    assert_eq!(sess.pool.nodes[x_caller_ref as usize], TermNode::BVar { idx: 1 });
}

#[test]
fn l4b_unison_hashes_rules_and_prove_jet_against_triage() {
    let mut sess = LatticeSession::new().unwrap();
    let outs = sess
        .eval_program(
            "
            (def id (lam (x) x))
            (def c42 42)
            (rule add-comm (+ ?x ?y) (+ ?y ?x))
            (rule fst-pair (fst (pair ?a ?b)) ?a)
            ",
        )
        .unwrap();
    let EvalOutput::Def { hash: id_hash, .. } = outs[0] else {
        panic!("expected Def id");
    };
    let short_hash = &hex_digest(&id_hash)[..12];

    // Reference `id` both by `#<short_hash>` AND by name `c42`, prove equivalence, and certify jet against ▽!
    let src2 = format!(
        "
        (prove (+ (#{} c42) 5) (+ 5 42))
        (prove-jet (lam (x) (fst (pair x 99))) id (▽ (▽ 7) ((▽ 1) 2)))
        (prove-jet (app id 42) 42)
        ",
        short_hash
    );
    let outs2 = sess.eval_program(&src2).unwrap();
    match &outs2[0] {
        EvalOutput::Proved { lhs_hash, rhs_hash, steps } => {
            assert!(*steps > 0);
            let eqs = sess.store.query_proved_eq(lhs_hash).unwrap();
            assert!(eqs.contains(rhs_hash));
        }
        other => panic!("expected Proved, got {:?}", other),
    }
    match &outs2[1] {
        EvalOutput::ProvedJet { fast_steps, lhs_hash, rhs_hash, .. } => {
            assert!(*fast_steps > 0);
            assert!(sess.store.query_proved_eq(lhs_hash).unwrap().contains(rhs_hash));
        }
        other => panic!("expected ProvedJet, got {:?}", other),
    }
    match &outs2[2] {
        EvalOutput::ProvedJet { .. } => {}
        other => panic!("expected ProvedJet, got {:?}", other),
    }

    // Direct Rust API sanity check on denote_core_to_triage + verify_jet_against_triage
    let id_tid = sess.store.resolve_name("id", &mut sess.pool).unwrap().unwrap().1;
    let id_triage = denote_core_to_triage(&mut sess.pool, id_tid).unwrap();
    let mut pb = ProofBuilder::new();
    let d = sess.pool.push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_LEAF, 0, &[]).unwrap();
    let app = sess.pool.push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[id_triage, d]).unwrap();
    let (nf, _) = triage_eval_with_proof(&mut sess.pool, &mut pb, app, 64);
    assert!(terms_struct_eq(&sess.pool, nf, &sess.pool, d));

    // Negative jet test: non-equivalent core terms must be rejected
    let c42 = sess.elaborate(&lattice::syntax::read_sexps("42").unwrap()[0]).unwrap();
    let c99 = sess.elaborate(&lattice::syntax::read_sexps("99").unwrap()[0]).unwrap();
    assert!(verify_jet_against_triage(&mut sess.pool, &sess.rules, c42, c99, &[], 64).is_err());

    // Persisted rules must round-trip from SlateStore
    let mut rpool = lattice::TermPool::new();
    let loaded = sess.store.load_rules(&mut rpool).unwrap();
    assert_eq!(loaded.len(), 2);
}

#[test]
fn l4b_bc_triage_abstraction_match_predicates_and_portable_bundles() {
    use lattice::store::{LatticeStore, ProofCert, TermBundle};
    use lattice::syntax::read_sexps;

    let mut sess = LatticeSession::new().unwrap();
    let outs = sess
        .eval_program(
            "
            (rule eq-refl (= ?x ?x) 1)
            (rule add-zero (+ ?x 0) ?x)
            (rule add-comm (+ ?x ?y) (+ ?y ?x))

            ; LambAda-style multi-arg lambda using B/C combinators in Triage
            (def compose (lam (f g x) (f (g x))))
            (def flip-pair (lam (x y) (pair y x)))

            ; tricu-style structural match over ▽ Leaf / Stem / Fork
            (def inspect-tree
              (lam (t)
                (match t
                  (leaf 100)
                  ((stem u) u)
                  ((fork u v) u))))

            ; LambAda-style expect assertion & disp-style predicate check
            (assert-eq (app flip-pair 7 8) (pair 8 7))
            (check-pred (lam (v) (= (+ v 0) v)) 42)
            ",
        )
        .unwrap();
    assert!(matches!(outs[6], EvalOutput::Proved { .. }));
    assert!(matches!(outs[7], EvalOutput::CheckedPred { .. }));

    // Verify B/C abstraction on compose: compose (▽ ▽) (▽ ▽) z -> (K (K z)) ... -> ▽ (via K)
    let compose_tid = sess
        .store
        .resolve_name("compose", &mut sess.pool)
        .unwrap()
        .unwrap()
        .1;
    let compose_triage = denote_core_to_triage(&mut sess.pool, compose_tid).unwrap();
    let mut b = TermBuilder::from_pool(std::mem::replace(&mut sess.pool, TermPool::new()));
    let d = b.nabla();
    let k = b.triage_k();
    let i = b.triage_i();
    let c1 = b.napp(compose_triage, k);
    let c2 = b.napp(c1, i);
    let c3 = b.napp(c2, d);
    let expected_kd = b.napp(k, d);
    sess.pool = b.into_pool();
    let mut pb = ProofBuilder::new();
    let (nf_comp, p_comp) = triage_eval_with_proof(&mut sess.pool, &mut pb, c3, 256);
    let p_pool = pb.into_pool();
    verify_proof(&sess.rules, &sess.pool, &p_pool, p_comp).unwrap();
    assert!(terms_struct_eq(&sess.pool, nf_comp, &sess.pool, expected_kd));

    // Verify `(match ...)` over Leaf, Stem(7), and Fork(11, 22) via Triage denotation
    let insp_tid = sess
        .store
        .resolve_name("inspect-tree", &mut sess.pool)
        .unwrap()
        .unwrap()
        .1;
    let insp_triage = denote_core_to_triage(&mut sess.pool, insp_tid).unwrap();
    let leaf_e = sess.elaborate(&read_sexps("▽").unwrap()[0]).unwrap();
    let stem_e = sess.elaborate(&read_sexps("(▽ 7)").unwrap()[0]).unwrap();
    let fork_e = sess.elaborate(&read_sexps("(▽ (▽ 11) 22)").unwrap()[0]).unwrap();
    let exp100 = sess.elaborate(&read_sexps("100").unwrap()[0]).unwrap();
    let exp7 = sess.elaborate(&read_sexps("7").unwrap()[0]).unwrap();
    let exp11 = sess.elaborate(&read_sexps("11").unwrap()[0]).unwrap();

    for (arg, exp) in [(leaf_e, exp100), (stem_e, exp7), (fork_e, exp11)] {
        let app = sess
            .pool
            .push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[insp_triage, arg])
            .unwrap();
        let mut pb_m = ProofBuilder::new();
        let (nf, pm) = triage_eval_with_proof(&mut sess.pool, &mut pb_m, app, 256);
        let pp = pb_m.into_pool();
        verify_proof(&sess.rules, &sess.pool, &pp, pm).unwrap();
        assert!(
            terms_struct_eq(&sess.pool, nf, &sess.pool, exp),
            "match arm mismatch: nf={:?} exp={:?}",
            sess.pool.nodes[nf as usize],
            sess.pool.nodes[exp as usize]
        );
    }

    // Portable Proof-Carrying Bundle export -> wire bytes -> import into a fresh LatticeStore
    let lhs_e = sess.elaborate(&read_sexps("(app flip-pair 7 8)").unwrap()[0]).unwrap();
    let rhs_e = sess.elaborate(&read_sexps("(pair 8 7)").unwrap()[0]).unwrap();
    let mut eg = EGraph::new();
    let ln = eg.add_term(&sess.pool, lhs_e);
    let rn = eg.add_term(&sess.pool, rhs_e);
    let (proofs, proot) = eg.prove_equiv(&sess.rules, ln, rn, 8).unwrap().unwrap();
    let cert = ProofCert::build(&sess.rules, eg.pool.clone(), proofs, proot).unwrap();

    let bundle = sess
        .store
        .export_bundle("flip-pair", None, 4096, 65536)
        .unwrap();
    let raw_bytes = bundle.to_bytes().unwrap();
    let decoded_b = TermBundle::from_bytes(&raw_bytes, 4096, 65536).unwrap();

    let mut store2 = LatticeStore::open_in_memory().unwrap();
    let imported_h = store2
        .import_bundle(&decoded_b, &sess.rules, 4096, 65536)
        .unwrap();
    assert_eq!(imported_h, bundle.root_digest);

    // Export certified bundle for `(app flip-pair 7 8)` with ProofCert
    let app_hash = sess.store.define_name("flip78", &sess.pool, lhs_e).unwrap();
    let cert_bundle = sess
        .store
        .export_bundle("flip78", Some(cert), 4096, 65536)
        .unwrap();
    let cert_bytes = cert_bundle.to_bytes().unwrap();
    let decoded_cert = TermBundle::from_bytes(&cert_bytes, 4096, 65536).unwrap();
    let h2 = store2
        .import_bundle(&decoded_cert, &sess.rules, 4096, 65536)
        .unwrap();
    assert_eq!(h2, app_hash);
    assert!(!store2.query_proved_eq(&app_hash).unwrap().is_empty());

    // Negative bundle tests: anti-bloat byte cap & tampered digest rejected
    assert!(TermBundle::from_bytes(&cert_bytes, 4096, 16).is_err());
    let mut tampered = decoded_cert.clone();
    tampered.root_digest[0] ^= 0xff;
    assert!(store2
        .import_bundle(&tampered, &sess.rules, 4096, 65536)
        .is_err());
}
