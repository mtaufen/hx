use lattice::dialect::{build_starter_rulebook, TermBuilder, RULE_SUB_SELF};
use lattice::egraph::EGraph;
use lattice::proof::verify_proof;
use lattice::term::{terms_struct_eq, TermNode};

#[test]
fn test_egraph_algebraic_saturation_and_verified_proof() {
    // Simplify: ((x + 0) * 1) + ((y - y) + (2 + 3))  --->  x + 5
    let mut b = TermBuilder::new();
    let x = b.sym(1);
    let y = b.sym(2);
    let zero = b.i64(0);
    let one = b.i64(1);
    let two = b.i64(2);
    let three = b.i64(3);

    let x0 = b.add(x, zero);
    let x0_1 = b.mul(x0, one);
    let yy = b.sub(y, y);
    let two_three = b.add(two, three);
    let right = b.add(yy, two_three);
    let expr = b.add(x0_1, right);
    let pool = b.into_pool();

    let rules = build_starter_rulebook();
    let mut eg = EGraph::new();
    let root_nid = eg.add_term(&pool, expr);
    let (best_tid, proofs, proof_root) = eg
        .simplify_and_verify(&rules, root_nid, 4)
        .expect("verified egraph proof");

    // Check best_tid is (x + 5) or (5 + x)
    let mut exp1 = TermBuilder::new();
    let ex1 = exp1.sym(1);
    let e51 = exp1.i64(5);
    let e_add1 = exp1.add(ex1, e51);
    let ep1 = exp1.into_pool();

    let mut exp2 = TermBuilder::new();
    let ex2 = exp2.sym(1);
    let e52 = exp2.i64(5);
    let e_add2 = exp2.add(e52, ex2);
    let ep2 = exp2.into_pool();

    assert!(
        terms_struct_eq(&eg.pool, best_tid, &ep1, e_add1)
            || terms_struct_eq(&eg.pool, best_tid, &ep2, e_add2),
        "unexpected simplified node: {:?}",
        eg.pool.nodes[best_tid as usize]
    );
    let (pl, pr) = verify_proof(&rules, &eg.pool, &proofs, proof_root).unwrap();
    assert_eq!(pl, eg.enodes[root_nid as usize].term_id);
    assert_eq!(pr, best_tid);
}

#[test]
fn test_egraph_mixed_beta_arith_and_tree_calculus_verified() {
    // Mix core λ-calculus + arith + Tree Calculus Δ inside a single e-graph!
    // Expr: (λx. x + (2 * 3)) ((K @ 10) @ 99)  --->  16
    let mut b = TermBuilder::new();
    let bv0 = b.bvar(0);
    let c2 = b.i64(2);
    let c3 = b.i64(3);
    let c10 = b.i64(10);
    let c99 = b.i64(99);
    let mul23 = b.mul(c2, c3);
    let body = b.add(bv0, mul23);
    let lam = b.lam(body);
    let k = b.tree_k();
    let k10 = b.tapp(k, c10);
    let k10_99 = b.tapp(k10, c99);
    let expr = b.app(lam, k10_99);
    let pool = b.into_pool();

    let rules = build_starter_rulebook();
    let mut eg = EGraph::new();
    let root_nid = eg.add_term(&pool, expr);
    let (best_tid, proofs, proof_root) = eg
        .simplify_and_verify(&rules, root_nid, 12)
        .expect("verified mixed beta+tree+arith proof");

    assert_eq!(eg.pool.nodes[best_tid as usize], TermNode::ConstI64 { val: 16 });
    verify_proof(&rules, &eg.pool, &proofs, proof_root).unwrap();
}

#[test]
fn test_egraph_slate_relational_ematching_and_cyclic_wcoj() {
    // Test nonlinear/shared-var pattern `(x - x)` and cyclic pattern `(x + y) * (y + x)`
    // compiled onto `slate::Query` (+ `slate::wcoj`)!
    let mut b = TermBuilder::new();
    let sx = b.sym(10);
    let sy = b.sym(20);
    let xx = b.sub(sx, sx);
    let xy = b.add(sx, sy);
    let yx = b.add(sy, sx);
    let prod = b.mul(xy, yx);
    let pool = b.into_pool();

    let mut eg = EGraph::new();
    let _xx_nid = eg.add_term(&pool, xx);
    let prod_nid = eg.add_term(&pool, prod);

    let rules = build_starter_rulebook();
    // 1. Nonlinear pattern `x - x` from starter rulebook via SlateDb query
    let sub_rule = rules.rules[RULE_SUB_SELF as usize];
    let matches_sub = eg
        .ematch_via_slate_query(&rules.pats, sub_rule.lhs)
        .expect("slate ematch x - x");
    assert_eq!(matches_sub.len(), 1);

    // 2. Cyclic triangle-like pattern: (m0 + m1) * (m1 + m0)
    let mut pb = TermBuilder::new();
    let m0 = pb.meta(0);
    let m1 = pb.meta(1);
    let p_xy = pb.add(m0, m1);
    let p_yx = pb.add(m1, m0);
    let p_prod = pb.mul(p_xy, p_yx);
    let pat_pool = pb.into_pool();

    let matches_cyc = eg
        .ematch_via_slate_query(&pat_pool, p_prod)
        .expect("slate ematch cyclic pattern");
    assert_eq!(matches_cyc.len(), 1);
    assert_eq!(matches_cyc[0].0, eg.find(prod_nid));

    // 3. Incremental persistent SlateDb cache (`ematch_via_slate_incremental`):
    //    sync initial nodes, add a new expression `(a + b) * (b + a)`, then saturate/merge
    //    and verify incremental matches stay identical to a fresh `ematch_via_slate_query`!
    let inc_sub1 = eg
        .ematch_via_slate_incremental(&rules.pats, sub_rule.lhs)
        .expect("inc ematch sub1");
    assert_eq!(inc_sub1.len(), 1);

    let mut b2 = TermBuilder::new();
    let sa = b2.sym(30);
    let sb = b2.sym(40);
    let ab = b2.add(sa, sb);
    let ba = b2.add(sb, sa);
    let prod2 = b2.mul(ab, ba);
    let pool2 = b2.into_pool();
    let _prod2_nid = eg.add_term(&pool2, prod2);

    let inc_cyc2 = eg
        .ematch_via_slate_incremental(&pat_pool, p_prod)
        .expect("inc ematch cyc2");
    assert_eq!(inc_cyc2.len(), 2);

    // Trigger merges & congruence rebuild (`x - x -> 0` and `(a + 0) -> a`)
    let mut b3 = TermBuilder::new();
    let s30 = b3.sym(30);
    let z30 = b3.i64(0);
    let a_plus_0 = b3.add(s30, z30);
    let pool3 = b3.into_pool();
    let _a0_nid = eg.add_term(&pool3, a_plus_0);
    eg.saturate_directed(&rules, 4, 4096);

    let mut inc_after = eg
        .ematch_via_slate_incremental(&pat_pool, p_prod)
        .expect("inc ematch after merge");
    let mut fresh_after = eg
        .ematch_via_slate_query(&pat_pool, p_prod)
        .expect("fresh ematch after merge");
    let norm = |v: Vec<(u32, std::collections::HashMap<u32, u32>)>| {
        let mut out: Vec<(u32, Vec<(u32, u32)>)> = v
            .into_iter()
            .map(|(c, m)| {
                let mut pairs: Vec<(u32, u32)> = m.into_iter().collect();
                pairs.sort();
                (c, pairs)
            })
            .collect();
        out.sort();
        out
    };
    assert_eq!(norm(inc_after.drain(..).collect()), norm(fresh_after.drain(..).collect()));
}
