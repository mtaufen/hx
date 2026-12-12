use std::collections::HashMap;
use std::hint::black_box;
use std::time::Instant;

use lattice::cap::{CapHeap, PERM_READ, PERM_SCRUB, PERM_WRITE};
use lattice::dialect::{
    build_starter_rulebook, export_term_wire, import_term_wire_bounded, triage_eval_with_proof,
    ProofBuilder, TermBuilder,
};
use lattice::egraph::EGraph;
use lattice::lower::{
    denote_core_to_triage, eval_cap_expr, eval_ssa, lower_arith_to_ssa_with_proof,
    verify_jet_against_triage,
};
use lattice::proof::verify_proof;
use lattice::store::{LatticeStore, ProofCert, TermBundle};
use lattice::syntax::LatticeSession;

fn bench<F: FnMut()>(name: &str, iters: usize, mut f: F) {
    for _ in 0..(iters / 10).max(5) {
        f();
    }
    let t0 = Instant::now();
    for _ in 0..iters {
        f();
    }
    let dt = t0.elapsed();
    let ns_per_op = dt.as_nanos() as f64 / iters as f64;
    if ns_per_op < 1_000.0 {
        println!("{:<56} {:>10.1} ns/op  ({} iters)", name, ns_per_op, iters);
    } else if ns_per_op < 1_000_000.0 {
        println!(
            "{:<56} {:>10.2} µs/op  ({} iters)",
            name,
            ns_per_op / 1_000.0,
            iters
        );
    } else {
        println!(
            "{:<56} {:>10.2} ms/op  ({} iters)",
            name,
            ns_per_op / 1_000_000.0,
            iters
        );
    }
}

fn main() {
    println!("=== LATTICE Release Benchmarks (opt-level=3, lto=thin) ===\n");

    let rules = build_starter_rulebook();

    // ------------------------------------------------------------------------
    // 1. TermPool + EGraph Saturation + Verus Proof Verification
    // ------------------------------------------------------------------------
    println!("--- 1. E-Graph Saturation, Proof Extraction & Verus Kernel Verification ---");
    let mut tb_alg = TermBuilder::new();
    let x = tb_alg.sym(1);
    let y = tb_alg.sym(2);
    let zero = tb_alg.i64(0);
    let one = tb_alg.i64(1);
    // ((x + 0) * 1) + ((y - y) + (3 + 4))
    let x0 = tb_alg.add(x, zero);
    let x01 = tb_alg.mul(x0, one);
    let yy = tb_alg.sub(y, y);
    let c3 = tb_alg.i64(3);
    let c4 = tb_alg.i64(4);
    let c34 = tb_alg.add(c3, c4);
    let rhs = tb_alg.add(yy, c34);
    let alg_expr = tb_alg.add(x01, rhs);
    let alg_pool = tb_alg.into_pool();

    // Baseline raw Rust arithmetic evaluation
    bench("Raw Rust arithmetic baseline ((x+0)*1 + (y-y) + 7)", 500_000, || {
        let xv = black_box(19i64);
        let yv = black_box(23i64);
        let res = (xv + 0) * 1 + (yv - yv) + (3 + 4);
        black_box(res);
    });

    // EGraph simplify_and_verify (saturate + extract + explain + verify_proof)
    bench("EGraph::simplify_and_verify (arith+AC rules, 3 iters)", 5_000, || {
        let mut eg = EGraph::new();
        let root = eg.add_term(&alg_pool, alg_expr);
        let (best, proofs, pr) = eg.simplify_and_verify(&rules, root, 3).unwrap();
        black_box((best, proofs.steps.len(), pr));
    });
    bench("EGraph::simplify_and_verify (arith+AC rules, 6 iters)", 200, || {
        let mut eg = EGraph::new();
        let root = eg.add_term(&alg_pool, alg_expr);
        let (best, proofs, pr) = eg.simplify_and_verify(&rules, root, 6).unwrap();
        black_box((best, proofs.steps.len(), pr));
    });

    // Benchmark fresh vs incremental `slate` relational e-matching
    let mut eg_slate = EGraph::new();
    let _r_slate = eg_slate.add_term(&alg_pool, alg_expr);
    let mut pat_tb = TermBuilder::new();
    let m0 = pat_tb.meta(0);
    let m1 = pat_tb.meta(1);
    let pat_add = pat_tb.add(m0, m1);
    let pat_pool = pat_tb.into_pool();
    bench("ematch_via_slate_query (fresh SlateDb per call)", 200, || {
        let m = eg_slate.ematch_via_slate_query(&pat_pool, pat_add).unwrap();
        black_box(m.len());
    });
    // Prime persistent slate_cache once, then measure cached incremental queries (0-delta + query)
    let _ = eg_slate.ematch_via_slate_incremental(&pat_pool, pat_add).unwrap();
    bench("ematch_via_slate_incremental (cached SlateDb, 0-delta)", 1_000, || {
        let m = eg_slate.ematch_via_slate_incremental(&pat_pool, pat_add).unwrap();
        black_box(m.len());
    });
    let mut eg_inc = EGraph::new();
    let _ = eg_inc.add_term(&alg_pool, alg_expr);
    let _ = eg_inc.sync_slate_db().unwrap();
    let mut delta_val = 100i64;
    bench("ematch_via_slate_incremental (+1 new enode delta sync)", 500, || {
        delta_val += 1;
        let z = eg_inc.add_i64(delta_val);
        let _ = eg_inc.add_op(lattice::DIALECT_ARITH, lattice::OP_ARITH_ADD, 0, &[z, z]);
        let m = eg_inc.ematch_via_slate_incremental(&pat_pool, pat_add).unwrap();
        black_box(m.len());
    });

    // Standalone verify_proof speed on pre-built ProofPool
    let mut eg_pre = EGraph::new();
    let root_pre = eg_pre.add_term(&alg_pool, alg_expr);
    let (_best_pre, pre_proofs, pre_pr) = eg_pre.simplify_and_verify(&rules, root_pre, 3).unwrap();
    bench(
        &format!(
            "verify_proof() alone ({} proof steps)",
            pre_proofs.steps.len()
        ),
        100_000,
        || {
            let res = verify_proof(&rules, &eg_pre.pool, &pre_proofs, pre_pr).unwrap();
            black_box(res);
        },
    );

    // ------------------------------------------------------------------------
    // 2. Arith -> SSA Lowering + Translation Validation + Execution
    // ------------------------------------------------------------------------
    println!("\n--- 2. Arith -> SSA Lowering, Translation Validation & Execution ---");
    let mut ssa_pool = alg_pool.clone();
    let (ssa_tid, ssa_proofs, ssa_pr) =
        lower_arith_to_ssa_with_proof(&rules, &mut ssa_pool, alg_expr).unwrap();
    let mut sym_env = HashMap::new();
    sym_env.insert(1, 19i64);
    sym_env.insert(2, 23i64);

    bench("lower_arith_to_ssa_with_proof + verify_proof", 5_000, || {
        let mut p = alg_pool.clone();
        let (tid, proofs, pr) = lower_arith_to_ssa_with_proof(&rules, &mut p, alg_expr).unwrap();
        verify_proof(&rules, &p, &proofs, pr).unwrap();
        black_box(tid);
    });
    bench("verify_proof() on SSA lowering cert", 50_000, || {
        let res = verify_proof(&rules, &ssa_pool, &ssa_proofs, ssa_pr).unwrap();
        black_box(res);
    });
    bench("eval_ssa() on lowered SSA register chain", 20_000, || {
        let v = eval_ssa(&ssa_pool, ssa_tid, black_box(&sym_env)).unwrap();
        black_box(v);
    });

    // ------------------------------------------------------------------------
    // 3. Twizzler Capability Dialect (DIALECT_CAP) Optimization & Exec
    // ------------------------------------------------------------------------
    println!("\n--- 3. Twizzler Capability Dialect (DIALECT_CAP) ---");
    let mut cb = TermBuilder::new();
    let m0 = cb.sym(0);
    let cap_rw = cb.cap_ptr(0, 0, 8, PERM_READ | PERM_WRITE | PERM_SCRUB, 1);
    let cap_a1 = cb.cap_atten(cap_rw, 0, 4, PERM_READ | PERM_WRITE | PERM_SCRUB);
    let val77 = cb.i64(77);
    let m2 = cb.cap_store(m0, cap_a1, 1, val77);
    let cap_a2 = cb.cap_atten(cap_a1, 1, 2, PERM_READ);
    let loaded = cb.cap_load(m2, cap_a2, 0);
    let cap_pool = cb.into_pool();

    bench("EGraph::simplify_and_verify (CapReduce forwarding+atten)", 5_000, || {
        let mut eg = EGraph::new();
        let root = eg.add_term(&cap_pool, loaded);
        let (best, proofs, pr) = eg.simplify_and_verify(&rules, root, 6).unwrap();
        black_box((best, proofs.steps.len(), pr));
    });
    bench("eval_cap_expr() on CapHeap (atten+store+load)", 10_000, || {
        let mut heap = CapHeap::new();
        heap.alloc_region(8, 0).unwrap();
        let res = eval_cap_expr(&cap_pool, loaded, &mut heap).unwrap();
        black_box(res);
    });

    // ------------------------------------------------------------------------
    // 4. Option A Fast Path vs. 5-Rule Triage Calculus (▽) Oracle
    // ------------------------------------------------------------------------
    println!("\n--- 4. Option A Fast Path vs. 5-Rule Triage (▽) Oracle ---");
    let mut sess = LatticeSession::new().unwrap();
    sess.eval_program(
        "
        (def id (lam (x) x))
        (def fst_pair_id (lam (x) (fst (pair x 99))))
        (def compose (lam (f g x) (f (g x))))
        ",
    )
    .unwrap();
    let id_tid = sess.store.resolve_name("id", &mut sess.pool).unwrap().unwrap().1;
    let fst_id_tid = sess
        .store
        .resolve_name("fst_pair_id", &mut sess.pool)
        .unwrap()
        .unwrap()
        .1;
    let compose_tid = sess
        .store
        .resolve_name("compose", &mut sess.pool)
        .unwrap()
        .unwrap()
        .1;
    let mut tb_t = TermBuilder::from_pool(std::mem::replace(
        &mut sess.pool,
        lattice::TermPool::new(),
    ));
    let d_leaf = tb_t.nabla();
    let k_comb = tb_t.triage_k();
    let i_comb = tb_t.triage_i();
    let c7 = tb_t.i64(7);
    let c8 = tb_t.i64(8);
    let d7 = tb_t.napp(d_leaf, c7);
    let sample_fork = tb_t.napp(d7, c8);
    sess.pool = tb_t.into_pool();

    bench("Fast Option A: EGraph::prove_equiv (core fst(pair) == id)", 5_000, || {
        let mut eg = EGraph::new();
        let l = eg.add_term(&sess.pool, fst_id_tid);
        let r = eg.add_term(&sess.pool, id_tid);
        let res = eg.prove_equiv(&rules, l, r, 8).unwrap().unwrap();
        black_box(res.1);
    });
    bench("Oracle: verify_jet_against_triage (fast + ▽ denotation)", 1_000, || {
        let mut p = sess.pool.clone();
        let res = verify_jet_against_triage(&mut p, &rules, fst_id_tid, id_tid, &[sample_fork], 256)
            .unwrap();
        black_box(res.3);
    });
    bench("Triage B/C denote_core_to_triage + triage_eval (compose K I ▽)", 5_000, || {
        let mut p = sess.pool.clone();
        let ct = denote_core_to_triage(&mut p, compose_tid).unwrap();
        let a1 = p.push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[ct, k_comb]).unwrap();
        let a2 = p.push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[a1, i_comb]).unwrap();
        let a3 = p.push_op(lattice::DIALECT_TRIAGE, lattice::OP_TRIAGE_APP, 0, &[a2, d_leaf]).unwrap();
        let mut pb = ProofBuilder::new();
        let (nf, pr) = triage_eval_with_proof(&mut p, &mut pb, a3, 256);
        let pp = pb.into_pool();
        verify_proof(&rules, &p, &pp, pr).unwrap();
        black_box(nf);
    });

    // ------------------------------------------------------------------------
    // 5. STRATA01 Wire, Portable Proof-Carrying TermBundle & LatticeStore
    // ------------------------------------------------------------------------
    println!("\n--- 5. STRATA01 Wire, Portable TermBundle & LatticeStore ---");
    let cert = ProofCert::build(&rules, eg_pre.pool.clone(), pre_proofs.clone(), pre_pr).unwrap();
    let mut b_store = LatticeStore::open_in_memory().unwrap();
    let alg_name = "alg_expr";
    let pre_lhs_tid = cert.lhs_tid;
    b_store.define_name(alg_name, &eg_pre.pool, pre_lhs_tid).unwrap();
    let bundle = b_store
        .export_bundle(alg_name, Some(cert), 4096, 65536)
        .unwrap();
    let bundle_bytes = bundle.to_bytes().unwrap();

    bench(
        &format!("export_term_wire (STRATA01, {} nodes)", alg_pool.nodes.len()),
        5_000,
        || {
            let (d, w) = export_term_wire(&alg_pool, alg_expr).unwrap();
            black_box((d, w.len()));
        },
    );
    let (_d0, wire0) = export_term_wire(&alg_pool, alg_expr).unwrap();
    bench(
        &format!("import_term_wire_bounded ({} bytes)", wire0.len()),
        5_000,
        || {
            let mut p = lattice::TermPool::new();
            let res = import_term_wire_bounded(&wire0, &mut p, 4096, 65536).unwrap();
            black_box(res);
        },
    );
    bench(
        &format!(
            "TermBundle::from_bytes + import_bundle (fresh DB, {} B)",
            bundle_bytes.len()
        ),
        200,
        || {
            let mut dst = LatticeStore::open_in_memory().unwrap();
            let dec = TermBundle::from_bytes(&bundle_bytes, 4096, 65536).unwrap();
            let h = dst.import_bundle(&dec, &rules, 4096, 65536).unwrap();
            black_box(h);
        },
    );
    let mut reuse_dst = LatticeStore::open_in_memory().unwrap();
    bench(
        &format!(
            "TermBundle::from_bytes + import_bundle (open DB, {} B)",
            bundle_bytes.len()
        ),
        1_000,
        || {
            let dec = TermBundle::from_bytes(&bundle_bytes, 4096, 65536).unwrap();
            let h = reuse_dst.import_bundle(&dec, &rules, 4096, 65536).unwrap();
            black_box(h);
        },
    );
}
