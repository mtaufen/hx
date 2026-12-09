use lattice::cap::{
    attenuate, CapError, CapHeap, CapPtr, PERM_GRANT, PERM_READ, PERM_SCRUB, PERM_WRITE,
};
use lattice::dialect::{
    build_starter_rulebook, cap_offset_to_val64_ref44, decode_cap_strata, encode_cap_strata,
    hash_term_blake3, val64_ref44_to_offset, ProofBuilder, TermBuilder,
};
use lattice::egraph::EGraph;
use lattice::lower::{eval_cap_expr, CapVal};
use lattice::proof::{verify_proof, ProofError};
use lattice::store::LatticeStore;
use lattice::term::TermNode;
use strata::strata::StrataStore;

#[test]
fn test_cap_heap_attenuation_fot_and_secure_scrub() {
    let mut heap = CapHeap::new();
    let cap0 = heap.alloc_region(8, 0).unwrap();
    let cap1 = heap.alloc_region(4, 99).unwrap();

    // Write secret into obj0, then attenuate to read-only subslice [2..5]
    heap.cap_store(cap0, 2, 12345).unwrap();
    heap.cap_store(cap0, 3, 67890).unwrap();

    let ro_sub = attenuate(cap0, 2, 3, PERM_READ).unwrap();
    assert_eq!(heap.cap_load(ro_sub, 0).unwrap(), 12345);
    assert_eq!(heap.cap_load(ro_sub, 1).unwrap(), 67890);

    // Monotonicity: cannot write through read-only slice, cannot read OOB, cannot escalate perms!
    assert_eq!(heap.cap_store(ro_sub, 0, 1), Err(CapError::PermissionDenied));
    assert_eq!(heap.cap_load(ro_sub, 3), Err(CapError::OutOfBounds));
    assert_eq!(
        attenuate(ro_sub, 0, 2, PERM_READ | PERM_WRITE),
        Err(CapError::PermissionDenied)
    );
    assert_eq!(
        attenuate(ro_sub, 2, 2, PERM_READ),
        Err(CapError::OutOfBounds)
    );

    // Cross-object Twizzler FOT edge from obj0 -> obj1 (attenuated to READ only)
    let grant_cap1 = attenuate(cap1, 1, 2, PERM_READ | PERM_GRANT).unwrap();
    let fot_slot = heap.add_fot_edge(cap0, grant_cap1).unwrap();
    let deref1 = heap.deref_fot(ro_sub, fot_slot, PERM_READ).unwrap();
    assert_eq!(heap.cap_load(deref1, 0).unwrap(), 99);
    assert_eq!(heap.cap_store(deref1, 0, 1), Err(CapError::PermissionDenied));

    // Partial scrub is denied; full-region scrub zeroes every word & invalidates all stale aliases!
    assert_eq!(heap.secure_scrub_region(ro_sub), Err(CapError::PermissionDenied));
    let sub_with_scrub = attenuate(cap0, 1, 4, PERM_SCRUB).unwrap();
    assert_eq!(
        heap.secure_scrub_region(sub_with_scrub),
        Err(CapError::PartialScrubDenied)
    );

    heap.secure_scrub_region(cap0).unwrap();
    assert!(heap.regions[0].scrubbed);
    assert!(heap.regions[0].words.iter().all(|&w| w == 0));
    assert_eq!(heap.cap_load(ro_sub, 0), Err(CapError::UseAfterScrub));
    assert_eq!(heap.cap_load(cap0, 0), Err(CapError::UseAfterScrub));
}

#[test]
fn test_cap_reduce_verifier_rejects_forgeries() {
    let rules = build_starter_rulebook();

    // 1. Reject permission escalation in `atten`
    let mut b = TermBuilder::new();
    let ro = b.cap_ptr(0, 0, 8, PERM_READ, 1);
    let att_esc = b.cap_atten(ro, 0, 4, PERM_READ | PERM_WRITE);
    let rw_out = b.cap_ptr(0, 0, 4, PERM_READ | PERM_WRITE, 1);
    let pool = b.into_pool();

    let mut pb = ProofBuilder::new();
    let bad_p = pb.cap_reduce(att_esc, rw_out);
    assert_eq!(
        verify_proof(&rules, &pool, &pb.into_pool(), bad_p),
        Err(ProofError::CapReduceMismatch)
    );

    // 2. Reject out-of-bounds `atten`
    let mut b2 = TermBuilder::new();
    let c2 = b2.cap_ptr(0, 0, 4, PERM_READ, 1);
    let att_oob = b2.cap_atten(c2, 2, 3, PERM_READ);
    let oob_out = b2.cap_ptr(0, 2, 3, PERM_READ, 1);
    let pool2 = b2.into_pool();

    let mut pb2 = ProofBuilder::new();
    let bad_p2 = pb2.cap_reduce(att_oob, oob_out);
    assert_eq!(
        verify_proof(&rules, &pool2, &pb2.into_pool(), bad_p2),
        Err(ProofError::CapReduceMismatch)
    );

    // 3. Reject forwarding load from a different index
    let mut b3 = TermBuilder::new();
    let mem = b3.sym(0);
    let cw = b3.cap_ptr(0, 0, 4, PERM_READ | PERM_WRITE, 1);
    let v77 = b3.i64(77);
    let st = b3.cap_store(mem, cw, 1, v77);
    let ld = b3.cap_load(st, cw, 2);
    let pool3 = b3.into_pool();

    let mut pb3 = ProofBuilder::new();
    let bad_p3 = pb3.cap_reduce(ld, v77);
    assert_eq!(
        verify_proof(&rules, &pool3, &pb3.into_pool(), bad_p3),
        Err(ProofError::CapReduceMismatch)
    );
}

#[test]
fn test_egraph_optimizes_cap_attenuation_forwarding_and_dead_store_scrub() {
    let rules = build_starter_rulebook();

    // Case A: Nested attenuation + cross-object store commutation + load forwarding!
    // Program:
    //   load(store(store(mem, c_obj0, 2, 42), c_obj1, 0, 999),
    //        atten(atten(c_obj0, 1, 4, READ|WRITE), 1, 2, READ),
    //        0)
    // Expected EGraph simplification -> 42 (verified by Verus `verify_proof`)!
    let mut b = TermBuilder::new();
    let mem = b.sym(0);
    let c0 = b.cap_ptr(0, 0, 8, PERM_READ | PERM_WRITE | PERM_SCRUB, 1);
    let c1 = b.cap_ptr(1, 0, 4, PERM_READ | PERM_WRITE, 1);
    let v42 = b.i64(42);
    let v999 = b.i64(999);
    let st0 = b.cap_store(mem, c0, 2, v42);
    let st1 = b.cap_store(st0, c1, 0, v999);
    let att1 = b.cap_atten(c0, 1, 4, PERM_READ | PERM_WRITE);
    let att2 = b.cap_atten(att1, 1, 2, PERM_READ);
    let expr = b.cap_load(st1, att2, 0);
    let pool = b.into_pool();

    let mut eg = EGraph::new();
    let root_nid = eg.add_term(&pool, expr);
    let (best_tid, proofs, proof_root) = eg
        .simplify_and_verify(&rules, root_nid, 6)
        .expect("verified cap load-forwarding + atten fusion");
    assert_eq!(eg.pool.nodes[best_tid as usize], TermNode::ConstI64 { val: 42 });
    verify_proof(&rules, &eg.pool, &proofs, proof_root).unwrap();

    // Differential CapHeap execution: original and optimized produce identical value 42!
    let mut heap_orig = CapHeap::new();
    heap_orig.alloc_region(8, 0).unwrap();
    heap_orig.alloc_region(4, 0).unwrap();
    assert_eq!(
        eval_cap_expr(&eg.pool, eg.enodes[root_nid as usize].term_id, &mut heap_orig).unwrap(),
        CapVal::Int(42)
    );
    let mut heap_opt = CapHeap::new();
    assert_eq!(
        eval_cap_expr(&eg.pool, best_tid, &mut heap_opt).unwrap(),
        CapVal::Int(42)
    );

    // Case B: Dead secret store elimination right before `secure_scrub`!
    //   scrub(store(store(mem, sub_c0, 0, SECRET), c0, 5, SECRET2), c0)
    //   ===> scrub(mem, c0)
    let mut b2 = TermBuilder::new();
    let m2 = b2.sym(0);
    let full_c0 = b2.cap_ptr(0, 0, 8, PERM_READ | PERM_WRITE | PERM_SCRUB, 1);
    let sub_c0 = b2.cap_atten(full_c0, 2, 3, PERM_WRITE);
    let sec1 = b2.i64(0xDEAD_BEEF);
    let sec2 = b2.i64(0xCAFE_BABE);
    let s1 = b2.cap_store(m2, sub_c0, 0, sec1);
    let s2 = b2.cap_store(s1, full_c0, 5, sec2);
    let scrub_expr = b2.cap_scrub(s2, full_c0);
    let pool2 = b2.into_pool();

    let mut eg2 = EGraph::new();
    let r2 = eg2.add_term(&pool2, scrub_expr);
    let (best_scrub, proofs2, pr2) = eg2
        .simplify_and_verify(&rules, r2, 6)
        .expect("verified dead-store-before-scrub elimination");
    verify_proof(&rules, &eg2.pool, &proofs2, pr2).unwrap();

    // Expected simplified form is strictly `cap_scrub(mem, full_c0)` (size 8 = sym + cap_ptr(5 ints) + scrub)!
    let mut exp = TermBuilder::new();
    let em = exp.sym(0);
    let ecap = exp.cap_ptr(0, 0, 8, PERM_READ | PERM_WRITE | PERM_SCRUB, 1);
    let es = exp.cap_scrub(em, ecap);
    let epool = exp.into_pool();
    assert!(lattice::term::terms_struct_eq(&eg2.pool, best_scrub, &epool, es));

    // Both original and optimized scrub leave region 0 completely zeroed & invalidated!
    let mut h1 = CapHeap::new();
    let hc = h1.alloc_region(8, 11).unwrap();
    assert_eq!(eval_cap_expr(&eg2.pool, eg2.enodes[r2 as usize].term_id, &mut h1).unwrap(), CapVal::Mem);
    assert!(h1.regions[0].scrubbed && h1.regions[0].words.iter().all(|&w| w == 0));
    assert_eq!(h1.cap_load(hc, 0), Err(CapError::UseAfterScrub));

    let mut h2 = CapHeap::new();
    let hc2 = h2.alloc_region(8, 11).unwrap();
    assert_eq!(eval_cap_expr(&eg2.pool, best_scrub, &mut h2).unwrap(), CapVal::Mem);
    assert!(h2.regions[0].scrubbed && h2.regions[0].words.iter().all(|&w| w == 0));
    assert_eq!(h2.cap_load(hc2, 0), Err(CapError::UseAfterScrub));
}

#[test]
fn test_cap_ptr_strata_ref44_and_slate_persistence() {
    let cap = CapPtr {
        obj_id: 7,
        offset: 42,
        span: 16,
        perms: PERM_READ | PERM_GRANT,
        generation: 3,
    };

    // 1. Position-independent Ref44 Val64 roundtrip
    let v_ref = cap_offset_to_val64_ref44(cap);
    assert_eq!(val64_ref44_to_offset(v_ref), Some(42));

    // 2. Full CapPtr + Twizzler FOT Merkle Digest32 roundtrip in StrataStore
    let mut tb = TermBuilder::new();
    let target_term = tb.i64(9001);
    let tpool = tb.into_pool();
    let fot_digest = hash_term_blake3(&tpool, target_term).unwrap();

    let mut ss = StrataStore::new();
    let cap_ref = encode_cap_strata(&mut ss, cap, Some(fot_digest)).unwrap();
    let (dec_cap, dec_dig) = decode_cap_strata(&ss, cap_ref).unwrap();
    assert_eq!(dec_cap, cap);
    assert_eq!(dec_dig, Some(fot_digest));

    // 3. Persist verified capability rewrite proof into `LatticeStore` (`slate::SlateDb`)
    let mut b = TermBuilder::new();
    let mem = b.sym(0);
    let cw = b.cap_ptr(0, 0, 4, PERM_READ | PERM_WRITE, 1);
    let v77 = b.i64(77);
    let st = b.cap_store(mem, cw, 1, v77);
    let ld = b.cap_load(st, cw, 1);
    let mut eg = EGraph::new();
    let rnid = eg.add_term(&b.into_pool(), ld);
    let rules = build_starter_rulebook();
    let (_opt, proofs, pr) = eg.simplify_and_verify(&rules, rnid, 4).unwrap();

    let mut store = LatticeStore::open_in_memory().unwrap();
    let (hl, hr) = store
        .put_verified_proof(&rules, &eg.pool, &proofs, pr)
        .unwrap();
    assert_eq!(store.query_proved_eq(&hl).unwrap(), vec![hr]);
}
