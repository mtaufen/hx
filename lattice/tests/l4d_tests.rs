use lattice::dialect::{
    collect_term_refs, export_term_wire, hash_scc_component, import_term_wire, ProofBuilder,
    TermBuilder,
};
use lattice::egraph::EGraph;
use lattice::proof::{
    RuleBook, DIALECT_ARITH, DIALECT_CORE, OP_ARITH_ADD, OP_ARITH_MUL, OP_CORE_APP, OP_CORE_LAM,
};
use lattice::store::{LatticeStore, LatticeStoreError, Namespace, Patch, ProofCert};
use lattice::syntax::{hex_digest, EvalOutput, LatticeSession};
use lattice::term::{check_pool_wf, terms_struct_eq, TermPool};

#[test]
fn l4d_term_ref_and_cycle_ref_structural_eq_and_strata_roundtrip() {
    let h1 = [0x11u8; 32];
    let h2 = [0x22u8; 32];

    // Build identical terms in two pools with DIFFERENT hash-table insertion orders.
    let mut b1 = TermBuilder::new();
    let r1_a = b1.hash_ref(h1);
    let r2_a = b1.hash_ref(h2);
    let c0_a = b1.cycle_ref(0);
    let sum_a = b1.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[r1_a, r2_a]);
    let root_a = b1.op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[sum_a, c0_a]);
    let pool_a = b1.into_pool();

    let mut b2 = TermBuilder::new();
    // Insert h2 BEFORE h1 so hash_idx values are swapped!
    let r2_b = b2.hash_ref(h2);
    let r1_b = b2.hash_ref(h1);
    let c0_b = b2.cycle_ref(0);
    let sum_b = b2.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[r1_b, r2_b]);
    let root_b = b2.op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[sum_b, c0_b]);
    let pool_b = b2.into_pool();

    assert!(check_pool_wf(&pool_a));
    assert!(check_pool_wf(&pool_b));
    assert!(terms_struct_eq(&pool_a, root_a, &pool_b, root_b));

    // STRATA01 wire roundtrip + canonical BLAKE3 digest equality
    let (d_a, wire_a) = export_term_wire(&pool_a, root_a).unwrap();
    let (d_b, _wire_b) = export_term_wire(&pool_b, root_b).unwrap();
    assert_eq!(d_a, d_b);

    let mut decoded_pool = TermPool::new();
    let (d_dec, dec_id) = import_term_wire(&wire_a, &mut decoded_pool).unwrap();
    assert_eq!(d_dec, d_a);
    assert!(check_pool_wf(&decoded_pool));
    assert!(terms_struct_eq(&pool_a, root_a, &decoded_pool, dec_id));

    // collect_term_refs returns sorted unique digests
    let refs = collect_term_refs(&decoded_pool, dec_id);
    assert_eq!(refs, vec![h1, h2]);

    // EGraph + Slate e-matching with Ref & CycleRef
    let mut eg = EGraph::new();
    let nid = eg.add_term(&pool_a, root_a);
    let matches = eg.ematch_in_class(&pool_b, root_b, eg.find(nid), &Default::default());
    assert_eq!(matches.len(), 1);
    let slate_matches = eg.ematch_via_slate_query(&pool_b, root_b).unwrap();
    assert!(!slate_matches.is_empty());

    // TermBundle with ProofCert containing TermNode::Ref roundtrips cleanly
    let mut store = LatticeStore::open_in_memory().unwrap();
    store.define_name("ref_expr", &pool_a, root_a).unwrap();
    let rules = RuleBook {
        pats: TermPool::new(),
        rules: Vec::new(),
    };
    let mut pb = ProofBuilder::new();
    let refl = pb.refl(root_a);
    let cert = ProofCert::build(&rules, pool_a.clone(), pb.into_pool(), refl).unwrap();
    let bundle = store
        .export_bundle("ref_expr", Some(cert), 1024, 64 * 1024)
        .unwrap();
    let raw = bundle.to_bytes().unwrap();
    let decoded_bundle =
        lattice::store::TermBundle::from_bytes(&raw, 1024, 64 * 1024).unwrap();
    let mut store2 = LatticeStore::open_in_memory().unwrap();
    let imported_h = store2
        .import_bundle(&decoded_bundle, &rules, 1024, 64 * 1024)
        .unwrap();
    assert_eq!(imported_h, d_a);
}

#[test]
fn l4d_scc_mutual_recursion_hashing() {
    // Mutually recursive pair:
    //   even = lam(x. app(CycleRef(1), x))
    //   odd  = lam(x. app(CycleRef(0), x))
    let mut tb = TermBuilder::new();
    let x = tb.bvar(0);
    let call_odd = tb.cycle_ref(1);
    let call_even = tb.cycle_ref(0);
    let even_body = tb.op(DIALECT_CORE, OP_CORE_APP, 0, &[call_odd, x]);
    let even = tb.op(DIALECT_CORE, OP_CORE_LAM, 1, &[even_body]);
    let odd_body = tb.op(DIALECT_CORE, OP_CORE_APP, 0, &[call_even, x]);
    let odd = tb.op(DIALECT_CORE, OP_CORE_LAM, 1, &[odd_body]);
    let pool = tb.into_pool();

    let (scc_h, members) = hash_scc_component(&pool, &[even, odd]).unwrap();
    assert_eq!(members.len(), 2);
    assert_ne!(members[0], members[1]);
    assert_ne!(scc_h, members[0]);

    let mut store = LatticeStore::open_in_memory().unwrap();
    let (scc_h2, members2) = store.put_scc(&pool, &[even, odd]).unwrap();
    assert_eq!(scc_h, scc_h2);
    assert_eq!(members, members2);
}

#[test]
fn l4d_dependency_graph_forward_and_reverse_indexed() {
    let mut store = LatticeStore::open_in_memory().unwrap();

    // base = 42
    let mut tb = TermBuilder::new();
    let base_id = tb.i64(42);
    let base_h = store.put_term(&tb.pool, base_id).unwrap();

    // mid = (+ (ref base) 1)
    let r_base = tb.hash_ref(base_h);
    let one = tb.i64(1);
    let mid_id = tb.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[r_base, one]);
    let mid_h = store.put_term(&tb.pool, mid_id).unwrap();

    // top = (* (ref mid) (ref base))
    let r_mid = tb.hash_ref(mid_h);
    let top_id = tb.op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[r_mid, r_base]);
    let top_h = store.put_term(&tb.pool, top_id).unwrap();

    // Forward dependencies
    assert_eq!(store.get_term_deps(&base_h).unwrap(), Vec::<[u8; 32]>::new());
    assert_eq!(store.get_term_deps(&mid_h).unwrap(), vec![base_h]);
    let mut expected_top_deps = vec![base_h, mid_h];
    expected_top_deps.sort();
    assert_eq!(store.get_term_deps(&top_h).unwrap(), expected_top_deps);

    // Indexed reverse dependencies
    let mut expected_rev_base = vec![mid_h, top_h];
    expected_rev_base.sort();
    assert_eq!(store.get_reverse_deps(&base_h).unwrap(), expected_rev_base);
    assert_eq!(store.get_reverse_deps(&mid_h).unwrap(), vec![top_h]);
    assert_eq!(
        store.get_reverse_deps(&top_h).unwrap(),
        Vec::<[u8; 32]>::new()
    );

    // Indexed hash prefix resolution (even & odd hex lengths)
    let full_hex = hex_digest(&top_h);
    for prefix_len in [2usize, 3, 7, 16, 32] {
        let mut out_pool = TermPool::new();
        let resolved = store
            .resolve_hash_prefix(&full_hex[..prefix_len], &mut out_pool)
            .unwrap();
        assert_eq!(resolved.map(|(h, _)| h), Some(top_h));
    }
}

#[test]
fn l4d_unison_vcs_namespaces_causals_branches_and_3way_merge() {
    let mut store = LatticeStore::open_in_memory().unwrap();
    let h_a1 = [0x01u8; 32];
    let h_a2 = [0x02u8; 32];
    let h_a3 = [0x03u8; 32];
    let h_b1 = [0x11u8; 32];
    let h_b2 = [0x12u8; 32];
    let h_c1 = [0x21u8; 32];
    let h_d1 = [0x31u8; 32];

    // Commit 1 on main
    let mut ns_base = Namespace::new();
    ns_base.terms.insert("a".into(), h_a1);
    ns_base.terms.insert("b".into(), h_b1);
    let c1 = store
        .commit_namespace("main", &ns_base, None, "initial")
        .unwrap();

    // Fork `feature` from `c1`
    store.set_branch_head("feature", c1).unwrap();

    // Advance `main`: update `b` and add `c`
    let mut ns_main = ns_base.clone();
    ns_main.terms.insert("b".into(), h_b2);
    ns_main.terms.insert("c".into(), h_c1);
    let _c2 = store
        .commit_namespace("main", &ns_main, None, "main updates b, adds c")
        .unwrap();

    // Advance `feature`: update `a` and add `d`
    let mut ns_feat = ns_base.clone();
    ns_feat.terms.insert("a".into(), h_a2);
    ns_feat.terms.insert("d".into(), h_d1);
    let _c3 = store
        .commit_namespace("feature", &ns_feat, None, "feature updates a, adds d")
        .unwrap();

    // Clean 3-way merge of `feature` into `main`
    let res = store
        .merge_branch("main", "feature", "merge feature into main")
        .unwrap();
    assert!(res.conflicts.is_empty());
    let merge_ch = res.causal_hash.expect("clean merge must produce causal");
    assert_eq!(res.merged.terms.get("a"), Some(&h_a2));
    assert_eq!(res.merged.terms.get("b"), Some(&h_b2));
    assert_eq!(res.merged.terms.get("c"), Some(&h_c1));
    assert_eq!(res.merged.terms.get("d"), Some(&h_d1));

    // Verify 2-parent merge Causal & full history of 4 commits
    let merge_causal = store.get_causal(&merge_ch).unwrap();
    assert_eq!(merge_causal.parents.len(), 2);
    let history = store.branch_history("main", 16).unwrap();
    assert_eq!(history.len(), 4);

    // Conflicting 3-way merge: both branches modify `a` differently
    let mut ns_main_div = res.merged.clone();
    ns_main_div.terms.insert("a".into(), h_a3);
    let head_before = store
        .commit_namespace("main", &ns_main_div, None, "main sets a=a3")
        .unwrap();

    let mut ns_feat_div = res.merged.clone();
    ns_feat_div.terms.insert("a".into(), h_a1);
    store
        .commit_namespace("feature", &ns_feat_div, None, "feature sets a=a1")
        .unwrap();

    let conflict_res = store
        .merge_branch("main", "feature", "conflicting merge")
        .unwrap();
    assert_eq!(conflict_res.conflicts.len(), 1);
    assert_eq!(conflict_res.conflicts[0].name, "a");
    assert!(conflict_res.causal_hash.is_none());
    // Target branch head must remain untouched on conflict
    assert_eq!(store.get_branch_head("main").unwrap(), Some(head_before));
}

#[test]
fn l4d_proof_carrying_patch_auto_propagation_and_rejection() {
    let mut store = LatticeStore::open_in_memory().unwrap();
    let rules = RuleBook {
        pats: TermPool::new(),
        rules: Vec::new(),
    };

    // old_fn = (+ 1 2), new_fn = 3
    let mut tb = TermBuilder::new();
    let c1 = tb.i64(1);
    let c2 = tb.i64(2);
    let old_fn = tb.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[c1, c2]);
    let new_fn = tb.i64(3);
    let old_h = store.put_term(&tb.pool, old_fn).unwrap();
    let new_h = store.put_term(&tb.pool, new_fn).unwrap();

    // caller = (+ (ref old_fn) 10)
    let r_old = tb.hash_ref(old_h);
    let c10 = tb.i64(10);
    let caller_id = tb.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[r_old, c10]);
    let caller_h = store.put_term(&tb.pool, caller_id).unwrap();

    // grand_caller = (* (ref caller) 2)
    let r_caller = tb.hash_ref(caller_h);
    let grand_id = tb.op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[r_caller, c2]);
    let grand_h = store.put_term(&tb.pool, grand_id).unwrap();

    let mut ns = Namespace::new();
    ns.terms.insert("fn".into(), old_h);
    ns.terms.insert("caller".into(), caller_h);
    ns.terms.insert("grand_caller".into(), grand_h);

    let mut patch = Patch::new();
    patch.insert_edit(old_h, new_h, Some((old_h, new_h)));

    // 1. Without a verified proof in slate, require_verified_proof=true MUST reject!
    let err = store.apply_patch(&ns, &patch, true).unwrap_err();
    assert!(matches!(err, LatticeStoreError::UnverifiedPatchEdit));

    // 2. Persist a Verus-verified proof of (+ 1 2) ≡ 3
    let mut pb = ProofBuilder::new();
    let cf = pb.const_fold(old_fn, new_fn);
    let (pl, pr) = store
        .put_verified_proof(&rules, &tb.pool, &pb.into_pool(), cf)
        .unwrap();
    assert_eq!(pl, old_h);
    assert_eq!(pr, new_h);

    // 3. Now proof-carrying patch succeeds and transitively propagates to caller & grand_caller!
    let (updated_ns, changes) = store.apply_patch(&ns, &patch, true).unwrap();
    assert_eq!(updated_ns.terms.get("fn"), Some(&new_h));
    let new_caller_h = *updated_ns.terms.get("caller").unwrap();
    let new_grand_h = *updated_ns.terms.get("grand_caller").unwrap();
    assert_ne!(new_caller_h, caller_h);
    assert_ne!(new_grand_h, grand_h);
    assert!(changes.len() >= 3);

    // Verify new_caller now directly depends on new_h, and new_grand depends on new_caller_h!
    assert_eq!(store.get_term_deps(&new_caller_h).unwrap(), vec![new_h]);
    assert_eq!(
        store.get_term_deps(&new_grand_h).unwrap(),
        vec![new_caller_h]
    );

    // Commit patch + updated namespace to `main` and verify roundtrip
    let ch = store
        .commit_namespace("main", &updated_ns, Some(&patch), "verified fold patch")
        .unwrap();
    let causal = store.get_causal(&ch).unwrap();
    let ph = causal.patch_hash.expect("patch hash recorded");
    assert_eq!(store.get_patch(&ph).unwrap(), patch);
}

#[test]
fn l4d_artifact_cache_and_session_vcs_commands() {
    let mut store = LatticeStore::open_in_memory().unwrap();
    let term_h = [0xABu8; 32];

    assert!(store
        .get_cached_artifact(&term_h, "x86_64-linux", 2)
        .unwrap()
        .is_none());

    store
        .put_cached_artifact(
            &term_h,
            "x86_64-linux",
            2,
            &[0x48, 0x89, 0xC0, 0xC3],
            Some(b"proof-bytes"),
        )
        .unwrap();
    store
        .put_cached_artifact(&term_h, "aarch64-linux", 2, &[0xC0, 0x03, 0x5F, 0xD6], None)
        .unwrap();

    let (x86_code, x86_proof) = store
        .get_cached_artifact(&term_h, "x86_64-linux", 2)
        .unwrap()
        .unwrap();
    assert_eq!(x86_code, vec![0x48, 0x89, 0xC0, 0xC3]);
    assert_eq!(x86_proof.as_deref(), Some(b"proof-bytes".as_slice()));

    let (arm_code, arm_proof) = store
        .get_cached_artifact(&term_h, "aarch64-linux", 2)
        .unwrap()
        .unwrap();
    assert_eq!(arm_code, vec![0xC0, 0x03, 0x5F, 0xD6]);
    assert_eq!(arm_proof, None);

    // Different opt_level misses cache
    assert!(store
        .get_cached_artifact(&term_h, "x86_64-linux", 0)
        .unwrap()
        .is_none());

    // Session VCS commands: (def ...), (ref ...), (deps ...), (commit ...), (branch ...)
    let mut sess = LatticeSession::new().unwrap();
    let outs = sess
        .eval_program(
            r#"
            (def base 42)
            (def wrap (+ (ref base) 1))
            (deps wrap)
            (commit initial)
            (branch dev)
            (def extra (* (ref wrap) 2))
            (commit dev_work)
            "#,
        )
        .unwrap();
    assert_eq!(outs.len(), 7);
    let base_h = match &outs[0] {
        EvalOutput::Def { name, hash } => {
            assert_eq!(name, "base");
            *hash
        }
        other => panic!("unexpected output: {other:?}"),
    };
    match &outs[2] {
        EvalOutput::Deps { name, deps } => {
            assert_eq!(name, "wrap");
            assert_eq!(deps, &vec![base_h]);
        }
        other => panic!("unexpected output: {other:?}"),
    }
    assert!(matches!(&outs[3], EvalOutput::Commit { branch, .. } if branch == "main"));
    assert!(matches!(&outs[4], EvalOutput::Branch { name } if name == "dev"));
    assert!(matches!(&outs[6], EvalOutput::Commit { branch, .. } if branch == "dev"));
    assert!(sess.store.get_branch_head("main").unwrap().is_some());
    assert!(sess.store.get_branch_head("dev").unwrap().is_some());
}
