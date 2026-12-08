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
}
