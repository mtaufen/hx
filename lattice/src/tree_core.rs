use vstd::prelude::*;

verus! {

/// Canonical big-step Call-by-Value 5-rule Triage Calculus (`Combination`),
/// matching both Johannes Bader's Triage Calculus (`treecalcul.us`) and
/// Barry Jay's *Typing Rules Become Programs in Tree Calculus* (v4.0, `tree.v`).
///
/// Representation convention (values vs. expressions):
/// - As a **value**: `Lf` (leaf), `Sm(v)` (stem), `Fk(v1, v2)` (fork).
/// - As an **expression** (input to `spec_evaln` / `run_tree`):
///   - `Sm(v)` denotes the already-evaluated value `v`.
///   - `Fk(e1, e2)` denotes eager left-then-right CBV application of `e1` to `e2`.
///   - `Lf` is not a valid expression (no derivation).
#[cfg_attr(not(verus_only), derive(PartialEq, Eq, Debug))]
pub enum Comb {
    Lf,
    Sm(Box<Comb>),
    Fk(Box<Comb>, Box<Comb>),
}

/// Verified structural clone for `Comb`.
pub fn clone_comb(c: &Comb) -> (res: Comb)
    ensures
        res == *c,
    decreases *c,
{
    match c {
        Comb::Lf => Comb::Lf,
        Comb::Sm(x) => Comb::Sm(Box::new(clone_comb(&**x))),
        Comb::Fk(a, b) => Comb::Fk(Box::new(clone_comb(&**a)), Box::new(clone_comb(&**b))),
    }
}

/// Verified structural equality for `Comb`.
pub fn comb_eq(a: &Comb, b: &Comb) -> (res: bool)
    ensures
        res == (*a == *b),
    decreases *a,
{
    match (a, b) {
        (Comb::Lf, Comb::Lf) => true,
        (Comb::Sm(x), Comb::Sm(y)) => comb_eq(&**x, &**y),
        (Comb::Fk(a1, a2), Comb::Fk(b1, b2)) => comb_eq(&**a1, &**b1) && comb_eq(&**a2, &**b2),
        _ => false,
    }
}

// ============================================================================
// Core Combinators & Value/Expression Constructors
// ============================================================================

/// Value application `f @ u := Fk(Sm(f), Sm(u))`.
pub open spec fn spec_app(f: Comb, u: Comb) -> Comb {
    Comb::Fk(Box::new(Comb::Sm(Box::new(f))), Box::new(Comb::Sm(Box::new(u))))
}

/// Expression-to-value application `d @r u := Fk(d, Sm(u))`.
pub open spec fn spec_appr(d: Comb, u: Comb) -> Comb {
    Comb::Fk(Box::new(d), Box::new(Comb::Sm(Box::new(u))))
}

/// Triage fork `triage[f0, f1, f2] := Fk(Fk(f0, f1), f2)`.
pub open spec fn spec_triage(f0: Comb, f1: Comb, f2: Comb) -> Comb {
    Comb::Fk(Box::new(Comb::Fk(Box::new(f0), Box::new(f1))), Box::new(f2))
}

/// `K := Sm(Lf)`: `K @ x ==> K1(x)`, and `K1(x) @ y ==> x`.
pub open spec fn spec_k() -> Comb {
    Comb::Sm(Box::new(Comb::Lf))
}

/// `K1(y) := Fk(Lf, y)`: `K1(y) @ u ==> y`.
pub open spec fn spec_k1(y: Comb) -> Comb {
    Comb::Fk(Box::new(Comb::Lf), Box::new(y))
}

/// `S2(g, h) := Fk(Sm(g), h)`: `S2(g, h) @ u ==> (g @ u) @ (h @ u)`.
pub open spec fn spec_s2(g: Comb, h: Comb) -> Comb {
    Comb::Fk(Box::new(Comb::Sm(Box::new(g))), Box::new(h))
}

/// `I := S2(K, Lf)`: `I @ u ==> (K @ u) @ (Lf @ u) ==> u`.
pub open spec fn spec_i() -> Comb {
    spec_s2(spec_k(), Comb::Lf)
}

/// `KI := K1(I)` (also represents boolean `false`, while `K` represents `true`).
pub open spec fn spec_ki() -> Comb {
    spec_k1(spec_i())
}

/// Abstract type label `label[n] := S2(K, K1(n))`.
/// Computationally transparent: `label[n] @ u ==> u` for all `u`.
pub open spec fn spec_label(n: Comb) -> Comb {
    spec_s2(spec_k(), spec_k1(n))
}

/// Tagged value `tagged[c, n] := S2(K1(c), label[n])` (`c ∘ label[n]`).
/// Computationally transparent: `tagged[c, n] @ u ==> c @ u` (justifying tag erasure).
pub open spec fn spec_tagged(c: Comb, n: Comb) -> Comb {
    spec_s2(spec_k1(c), spec_label(n))
}

/// Structural predicate: is `t` a bare label `label[n]`?
pub open spec fn spec_label_of(t: Comb) -> Option<Comb> {
    match t {
        Comb::Fk(a, b) => match (*a, *b) {
            (Comb::Sm(k), Comb::Fk(lf, n)) => {
                if *k == spec_k() && *lf == Comb::Lf {
                    Some(*n)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Structural predicate: is `t` a tagged value `tagged[c, n]`?
pub open spec fn spec_tag_of(t: Comb) -> Option<(Comb, Comb)> {
    match t {
        Comb::Fk(a, b) => match *a {
            Comb::Sm(kc) => match *kc {
                Comb::Fk(lf, c) => {
                    if *lf == Comb::Lf {
                        match spec_label_of(*b) {
                            Some(n) => Some((*c, n)),
                            None => None,
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Exec constructors matching the spec combinators.
pub fn comb_app(f: Comb, u: Comb) -> (res: Comb)
    ensures
        res == spec_app(f, u),
{
    Comb::Fk(Box::new(Comb::Sm(Box::new(f))), Box::new(Comb::Sm(Box::new(u))))
}

pub fn comb_appr(d: Comb, u: Comb) -> (res: Comb)
    ensures
        res == spec_appr(d, u),
{
    Comb::Fk(Box::new(d), Box::new(Comb::Sm(Box::new(u))))
}

pub fn comb_triage(f0: Comb, f1: Comb, f2: Comb) -> (res: Comb)
    ensures
        res == spec_triage(f0, f1, f2),
{
    Comb::Fk(Box::new(Comb::Fk(Box::new(f0), Box::new(f1))), Box::new(f2))
}

pub fn comb_k() -> (res: Comb)
    ensures
        res == spec_k(),
{
    Comb::Sm(Box::new(Comb::Lf))
}

pub fn comb_k1(y: Comb) -> (res: Comb)
    ensures
        res == spec_k1(y),
{
    Comb::Fk(Box::new(Comb::Lf), Box::new(y))
}

pub fn comb_s2(g: Comb, h: Comb) -> (res: Comb)
    ensures
        res == spec_s2(g, h),
{
    Comb::Fk(Box::new(Comb::Sm(Box::new(g))), Box::new(h))
}

pub fn comb_i() -> (res: Comb)
    ensures
        res == spec_i(),
{
    comb_s2(comb_k(), Comb::Lf)
}

pub fn comb_ki() -> (res: Comb)
    ensures
        res == spec_ki(),
{
    comb_k1(comb_i())
}

pub fn comb_label(n: Comb) -> (res: Comb)
    ensures
        res == spec_label(n),
{
    comb_s2(comb_k(), comb_k1(n))
}

pub fn comb_tagged(c: Comb, n: Comb) -> (res: Comb)
    ensures
        res == spec_tagged(c, n),
{
    comb_s2(comb_k1(c), comb_label(n))
}

pub fn label_of(t: &Comb) -> (res: Option<Comb>)
    ensures
        res == spec_label_of(*t),
{
    match t {
        Comb::Fk(a, b) => match (&**a, &**b) {
            (Comb::Sm(k), Comb::Fk(lf, n)) => {
                if matches!(&**k, Comb::Sm(inner) if matches!(&**inner, Comb::Lf))
                    && matches!(&**lf, Comb::Lf)
                {
                    Some(clone_comb(&**n))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

pub fn tag_of(t: &Comb) -> (res: Option<(Comb, Comb)>)
    ensures
        res == spec_tag_of(*t),
{
    match t {
        Comb::Fk(a, b) => match &**a {
            Comb::Sm(kc) => match &**kc {
                Comb::Fk(lf, c) => {
                    if matches!(&**lf, Comb::Lf) {
                        match label_of(&**b) {
                            Some(n) => Some((clone_comb(&**c), n)),
                            None => None,
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

// ============================================================================
// Height-Indexed Big-Step CBV Evaluation (`spec_evaln` & `spec_eval`)
// ============================================================================

/// Quantifier-free height-indexed big-step CBV evaluator `spec_evaln_opt(k, e)`.
/// Returns `Some(v)` iff expression `e` evaluates to value `v` within height `k`.
pub open spec fn spec_evaln_opt(k: nat, e: Comb) -> Option<Comb>
    decreases k,
{
    if k == 0 {
        None
    } else {
        let n = (k - 1) as nat;
        match e {
            Comb::Lf => None,
            Comb::Sm(inner) => Some(*inner),
            Comb::Fk(e1, e2) => match *e1 {
                Comb::Lf => None,
                Comb::Fk(_, _) => match spec_evaln_opt(n, *e1) {
                    Some(v1) => spec_evaln_opt(n, Comb::Fk(Box::new(Comb::Sm(Box::new(v1))), e2)),
                    None => None,
                },
                Comb::Sm(v1) => match *e2 {
                    Comb::Lf => None,
                    Comb::Fk(_, _) => match spec_evaln_opt(n, *e2) {
                        Some(v2) => spec_evaln_opt(n, spec_app(*v1, v2)),
                        None => None,
                    },
                    Comb::Sm(v2) => match *v1 {
                        Comb::Lf => Some(Comb::Sm(v2)),
                        Comb::Sm(x1) => Some(Comb::Fk(x1, v2)),
                        Comb::Fk(a, b) => match *a {
                            Comb::Lf => Some(*b),
                            Comb::Sm(g) => spec_evaln_opt(
                                n,
                                Comb::Fk(
                                    Box::new(spec_app(*g, *v2)),
                                    Box::new(spec_app(*b, *v2)),
                                ),
                            ),
                            Comb::Fk(f0, f1) => match *v2 {
                                Comb::Lf => Some(*f0),
                                Comb::Sm(x) => spec_evaln_opt(n, spec_app(*f1, *x)),
                                Comb::Fk(x1, x2) => {
                                    spec_evaln_opt(n, spec_appr(spec_app(*b, *x1), *x2))
                                }
                            },
                        },
                    },
                },
            },
        }
    }
}

/// Height-indexed big-step CBV evaluation relation `evaln(k, e, v)`.
pub open spec fn spec_evaln(k: nat, e: Comb, v: Comb) -> bool {
    spec_evaln_opt(k, e) == Some(v)
}

/// Big-step CBV evaluation `e ==> v`.
pub open spec fn spec_eval(e: Comb, v: Comb) -> bool {
    exists |k: nat| #[trigger] spec_evaln(k, e, v)
}

// ============================================================================
// Verified Metatheory: Monotonicity, Determinism & Tag-Erasure Soundness
// ============================================================================

pub proof fn lemma_evaln_mono(n: nat, m: nat, e: Comb, v: Comb)
    requires
        spec_evaln(n, e, v),
        n <= m,
    ensures
        spec_evaln(m, e, v),
    decreases n,
{
    if n == 0 {
        return;
    }
    let n1 = (n - 1) as nat;
    let m1 = (m - 1) as nat;
    match e {
        Comb::Lf => {}
        Comb::Sm(_) => {}
        Comb::Fk(e1, e2) => match *e1 {
            Comb::Lf => {}
            Comb::Fk(_, _) => {
                if let Some(v1) = spec_evaln_opt(n1, *e1) {
                    lemma_evaln_mono(n1, m1, *e1, v1);
                    lemma_evaln_mono(n1, m1, Comb::Fk(Box::new(Comb::Sm(Box::new(v1))), e2), v);
                }
            }
            Comb::Sm(v1) => match *e2 {
                Comb::Lf => {}
                Comb::Fk(_, _) => {
                    if let Some(v2) = spec_evaln_opt(n1, *e2) {
                        lemma_evaln_mono(n1, m1, *e2, v2);
                        lemma_evaln_mono(n1, m1, spec_app(*v1, v2), v);
                    }
                }
                Comb::Sm(v2) => match *v1 {
                    Comb::Lf => {}
                    Comb::Sm(_) => {}
                    Comb::Fk(a, b) => match *a {
                        Comb::Lf => {}
                        Comb::Sm(g) => {
                            lemma_evaln_mono(
                                n1,
                                m1,
                                Comb::Fk(
                                    Box::new(spec_app(*g, *v2)),
                                    Box::new(spec_app(*b, *v2)),
                                ),
                                v,
                            );
                        }
                        Comb::Fk(_, f1) => match *v2 {
                            Comb::Lf => {}
                            Comb::Sm(x) => {
                                lemma_evaln_mono(n1, m1, spec_app(*f1, *x), v);
                            }
                            Comb::Fk(x1, x2) => {
                                lemma_evaln_mono(n1, m1, spec_appr(spec_app(*b, *x1), *x2), v);
                            }
                        },
                    },
                },
            },
        },
    }
}

pub proof fn lemma_evaln_deterministic(k1: nat, k2: nat, e: Comb, v1: Comb, v2: Comb)
    requires
        spec_evaln(k1, e, v1),
        spec_evaln(k2, e, v2),
    ensures
        v1 == v2,
{
    let m: nat = if k1 >= k2 { k1 } else { k2 };
    lemma_evaln_mono(k1, m, e, v1);
    lemma_evaln_mono(k2, m, e, v2);
}

pub proof fn lemma_eval_deterministic(e: Comb, v1: Comb, v2: Comb)
    requires
        spec_eval(e, v1),
        spec_eval(e, v2),
    ensures
        v1 == v2,
{
    let k1 = choose |k: nat| spec_evaln(k, e, v1);
    let k2 = choose |k: nat| spec_evaln(k, e, v2);
    lemma_evaln_deterministic(k1, k2, e, v1, v2);
}

/// Height-aware inversion for `S2(g, h) @ u ==> w`.
pub proof fn lemma_evaln_s2_inv(k: nat, g: Comb, h: Comb, u: Comb, w: Comb)
    requires
        spec_evaln(k, spec_app(spec_s2(g, h), u), w),
    ensures
        exists |j: nat, a: Comb, b: Comb|
            j < k
                && spec_evaln(j, spec_app(g, u), a)
                && spec_evaln(j, spec_app(h, u), b)
                && spec_evaln(j, spec_app(a, b), w),
{
    reveal_with_fuel(spec_evaln_opt, 4);
    assert(k >= 1);
    let k1 = (k - 1) as nat;
    assert(k1 >= 1);
    let k2 = (k1 - 1) as nat;
    let a = spec_evaln_opt(k2, spec_app(g, u))->Some_0;
    assert(spec_evaln(k2, spec_app(g, u), a));
    assert(k2 >= 1);
    let k3 = (k2 - 1) as nat;
    let b = spec_evaln_opt(k3, spec_app(h, u))->Some_0;
    assert(spec_evaln(k3, spec_app(h, u), b));
    assert(spec_evaln(k3, spec_app(a, b), w));
    lemma_evaln_mono(k3, k2, spec_app(h, u), b);
    lemma_evaln_mono(k3, k2, spec_app(a, b), w);
    assert(k2 < k);
}

/// Height-aware inversion for `triage[f0, f1, f2] @ Sm(x) ==> w`.
pub proof fn lemma_evaln_stem_inv(k: nat, f0: Comb, f1: Comb, f2: Comb, x: Comb, w: Comb)
    requires
        spec_evaln(k, spec_app(spec_triage(f0, f1, f2), Comb::Sm(Box::new(x))), w),
    ensures
        exists |j: nat| j < k && spec_evaln(j, spec_app(f1, x), w),
{
    let j = (k - 1) as nat;
    assert(j < k && spec_evaln(j, spec_app(f1, x), w));
}

/// Height-aware inversion for `triage[f0, f1, f2] @ Fk(x1, x2) ==> w`.
pub proof fn lemma_evaln_fork_inv(
    k: nat,
    f0: Comb,
    f1: Comb,
    f2: Comb,
    x1: Comb,
    x2: Comb,
    w: Comb,
)
    requires
        spec_evaln(
            k,
            spec_app(spec_triage(f0, f1, f2), Comb::Fk(Box::new(x1), Box::new(x2))),
            w,
        ),
    ensures
        exists |j: nat, a: Comb|
            j < k && spec_evaln(j, spec_app(f2, x1), a) && spec_evaln(j, spec_app(a, x2), w),
{
    reveal_with_fuel(spec_evaln_opt, 3);
    assert(k >= 1);
    let k1 = (k - 1) as nat;
    assert(k1 >= 1);
    let k2 = (k1 - 1) as nat;
    let a = spec_evaln_opt(k2, spec_app(f2, x1))->Some_0;
    assert(k2 < k && spec_evaln(k2, spec_app(f2, x1), a) && spec_evaln(k2, spec_app(a, x2), w));
}

/// `label[n]` is the runtime identity function: `label[n] @ u ==> u`.
pub proof fn lemma_label_app(n: Comb, u: Comb)
    ensures
        spec_evaln(4, spec_app(spec_label(n), u), u),
        spec_eval(spec_app(spec_label(n), u), u),
{
    reveal_with_fuel(spec_evaln_opt, 5);
    assert(spec_evaln(4, spec_app(spec_label(n), u), u));
}

/// **Tag-Erasure Soundness Theorem**: applying a tagged value `tagged[c, n]` to `u`
/// evaluates to `w` iff the erased carrier `c` applied to `u` evaluates to `w` (at strictly
/// smaller derivation height `j < k`).
pub proof fn lemma_evaln_tagged_inv(k: nat, c: Comb, n: Comb, u: Comb, w: Comb)
    requires
        spec_evaln(k, spec_app(spec_tagged(c, n), u), w),
    ensures
        exists |j: nat| j < k && spec_evaln(j, spec_app(c, u), w),
{
    lemma_evaln_s2_inv(k, spec_k1(c), spec_label(n), u, w);
    let (j, a, b) = choose |j: nat, a: Comb, b: Comb|
        j < k
            && spec_evaln(j, spec_app(spec_k1(c), u), a)
            && spec_evaln(j, spec_app(spec_label(n), u), b)
            && spec_evaln(j, spec_app(a, b), w);
    assert(spec_evaln(1, spec_app(spec_k1(c), u), c));
    lemma_evaln_deterministic(j, 1, spec_app(spec_k1(c), u), a, c);
    lemma_label_app(n, u);
    lemma_evaln_deterministic(j, 4, spec_app(spec_label(n), u), b, u);
    assert(j < k && spec_evaln(j, spec_app(c, u), w));
}

/// Forward direction of tag transparency: if `c @ u ==> w`, then `tagged[c, n] @ u ==> w`.
pub proof fn lemma_evaln_tagged_fwd(k: nat, c: Comb, n: Comb, u: Comb, w: Comb)
    requires
        spec_evaln(k, spec_app(c, u), w),
    ensures
        spec_eval(spec_app(spec_tagged(c, n), u), w),
{
    reveal_with_fuel(spec_evaln_opt, 4);
    let m: nat = if k >= 4 { k } else { 4 };
    lemma_evaln_mono(k, m, spec_app(c, u), w);
    lemma_label_app(n, u);
    lemma_evaln_mono(4, m, spec_app(spec_label(n), u), u);
    assert(spec_evaln(1, spec_app(spec_k1(c), u), c));
    lemma_evaln_mono(1, m + 1, spec_app(spec_k1(c), u), c);
    assert(spec_evaln(m + 3, spec_app(spec_tagged(c, n), u), w));
}

// ============================================================================
// Verified Fuel-Bounded Big-Step CBV Evaluator (`run_tree` & `run_sound`)
// ============================================================================

/// Fuel-bounded big-step CBV evaluator for 5-rule Triage Calculus.
/// Proved both sound and complete wrt `spec_evaln_opt(fuel, *e)`.
pub fn run_tree(fuel: usize, e: &Comb) -> (res: Option<Comb>)
    ensures
        res == spec_evaln_opt(fuel as nat, *e),
        match res {
            Some(v) => spec_evaln(fuel as nat, *e, v) && spec_eval(*e, v),
            None => true,
        },
    decreases fuel,
{
    if fuel == 0 {
        return None;
    }
    let f1 = fuel - 1;
    match e {
        Comb::Lf => None,
        Comb::Sm(v) => Some(clone_comb(&**v)),
        Comb::Fk(e1, e2) => match &**e1 {
            Comb::Lf => None,
            Comb::Fk(_, _) => {
                let v1 = match run_tree(f1, &**e1) {
                    Some(v) => v,
                    None => return None,
                };
                let next = Comb::Fk(Box::new(Comb::Sm(Box::new(v1))), Box::new(clone_comb(&**e2)));
                run_tree(f1, &next)
            }
            Comb::Sm(v1) => match &**e2 {
                Comb::Lf => None,
                Comb::Fk(_, _) => {
                    let v2 = match run_tree(f1, &**e2) {
                        Some(v) => v,
                        None => return None,
                    };
                    let next = comb_app(clone_comb(&**v1), v2);
                    run_tree(f1, &next)
                }
                Comb::Sm(v2) => match &**v1 {
                    Comb::Lf => Some(Comb::Sm(Box::new(clone_comb(&**v2)))),
                    Comb::Sm(x1) => Some(Comb::Fk(
                        Box::new(clone_comb(&**x1)),
                        Box::new(clone_comb(&**v2)),
                    )),
                    Comb::Fk(a, b) => match &**a {
                        Comb::Lf => Some(clone_comb(&**b)),
                        Comb::Sm(g) => {
                            let gv2 = comb_app(clone_comb(&**g), clone_comb(&**v2));
                            let bv2 = comb_app(clone_comb(&**b), clone_comb(&**v2));
                            let next = Comb::Fk(Box::new(gv2), Box::new(bv2));
                            run_tree(f1, &next)
                        }
                        Comb::Fk(f0, f1_branch) => match &**v2 {
                            Comb::Lf => Some(clone_comb(&**f0)),
                            Comb::Sm(x) => {
                                let next = comb_app(clone_comb(&**f1_branch), clone_comb(&**x));
                                run_tree(f1, &next)
                            }
                            Comb::Fk(x1, x2) => {
                                let bx1 = comb_app(clone_comb(&**b), clone_comb(&**x1));
                                let next = comb_appr(bx1, clone_comb(&**x2));
                                run_tree(f1, &next)
                            }
                        },
                    },
                },
            },
        },
    }
}

} // verus!

#[cfg(not(verus_only))]
impl Clone for Comb {
    fn clone(&self) -> Self {
        clone_comb(self)
    }
}
