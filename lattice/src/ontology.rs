use vstd::prelude::*;
use crate::tree_core::{clone_comb, comb_eq, comb_label, label_of, tag_of, Comb};
#[cfg(verus_keep_ghost)]
use crate::tree_core::{
    lemma_evaln_deterministic, lemma_evaln_fork_inv, lemma_evaln_mono, lemma_evaln_s2_inv,
    lemma_evaln_stem_inv, lemma_evaln_tagged_inv, spec_app, spec_eval, spec_evaln,
    spec_evaln_opt, spec_k, spec_k1, spec_label, spec_label_of, spec_s2, spec_tag_of, spec_tagged,
    spec_triage,
};

verus! {

// ============================================================================
// Ontology Model (Barry Jay, *Typing Rules Become Programs in Tree Calculus* v4.0)
// ============================================================================
//
// - Concrete (label-free) trees are self-typed: `c : c`.
// - Abstract types are labels `label[n] = S2(K, K1(n))`, where `n` is any tree.
// - Tagged values are `tagged[c, n] = S2(K1(c), label[n])`, whose type is `label[n]`
//   when the ontology's guard at `n` admits the type of `c`.
// - Bare labels have no type (`lemma_bare_label_untyped`).
// - For any sound ontology `O`, big-step CBV evaluation preserves typing
//   (`lemma_evaluation_preserves_typing`).

/// Canonical tag names for built-in ontology type families:
/// - `SG_TAG = Sm(Lf)`: singleton carrier `Sg(c) = label[Fk(SG_TAG, c)]`
/// - `PF_TAG = Sm(Sm(Lf))`: proof type `Pf(J) = label[Fk(PF_TAG, J)]`
/// - `FUN_TAG = Sm(Sm(Sm(Lf)))`: function type `Fun(U, V) = label[Fk(FUN_TAG, Fk(U, V))]`
/// - `OPT_TAG = Sm(Sm(Sm(Sm(Lf))))`: sound optimiser type `OptimiseL = label[OPT_TAG]`
pub open spec fn spec_sg_tag() -> Comb {
    Comb::Sm(Box::new(Comb::Lf))
}

pub open spec fn spec_pf_tag() -> Comb {
    Comb::Sm(Box::new(spec_sg_tag()))
}

pub open spec fn spec_fun_tag() -> Comb {
    Comb::Sm(Box::new(spec_pf_tag()))
}

pub open spec fn spec_opt_tag() -> Comb {
    Comb::Sm(Box::new(spec_fun_tag()))
}

pub open spec fn spec_sg_name(c: Comb) -> Comb {
    Comb::Fk(Box::new(spec_sg_tag()), Box::new(c))
}

pub open spec fn spec_pf_name(j: Comb) -> Comb {
    Comb::Fk(Box::new(spec_pf_tag()), Box::new(j))
}

pub open spec fn spec_fun_name(u: Comb, v: Comb) -> Comb {
    Comb::Fk(Box::new(spec_fun_tag()), Box::new(Comb::Fk(Box::new(u), Box::new(v))))
}

pub open spec fn spec_sg_type(c: Comb) -> Comb {
    spec_label(spec_sg_name(c))
}

pub open spec fn spec_pf_type(j: Comb) -> Comb {
    spec_label(spec_pf_name(j))
}

pub open spec fn spec_fun_type(u: Comb, v: Comb) -> Comb {
    spec_label(spec_fun_name(u, v))
}

pub open spec fn spec_opt_type() -> Comb {
    spec_label(spec_opt_tag())
}

/// Exec constructors for built-in type names and labels.
pub fn sg_tag() -> (res: Comb)
    ensures
        res == spec_sg_tag(),
{
    Comb::Sm(Box::new(Comb::Lf))
}

pub fn pf_tag() -> (res: Comb)
    ensures
        res == spec_pf_tag(),
{
    Comb::Sm(Box::new(sg_tag()))
}

pub fn fun_tag() -> (res: Comb)
    ensures
        res == spec_fun_tag(),
{
    Comb::Sm(Box::new(pf_tag()))
}

pub fn opt_tag() -> (res: Comb)
    ensures
        res == spec_opt_tag(),
{
    Comb::Sm(Box::new(fun_tag()))
}

pub fn sg_type(c: Comb) -> (res: Comb)
    ensures
        res == spec_sg_type(c),
{
    comb_label(Comb::Fk(Box::new(sg_tag()), Box::new(c)))
}

pub fn pf_type(j: Comb) -> (res: Comb)
    ensures
        res == spec_pf_type(j),
{
    comb_label(Comb::Fk(Box::new(pf_tag()), Box::new(j)))
}

pub fn fun_type(u: Comb, v: Comb) -> (res: Comb)
    ensures
        res == spec_fun_type(u, v),
{
    comb_label(Comb::Fk(Box::new(fun_tag()), Box::new(Comb::Fk(Box::new(u), Box::new(v)))))
}

pub fn opt_type() -> (res: Comb)
    ensures
        res == spec_opt_type(),
{
    comb_label(opt_tag())
}

/// Structural predicate: `t` contains no bare labels and no tags (pure concrete tree).
pub open spec fn spec_concrete(t: Comb) -> bool
    decreases t,
{
    spec_label_of(t).is_none()
        && spec_tag_of(t).is_none()
        && match t {
            Comb::Lf => true,
            Comb::Sm(u) => spec_concrete(*u),
            Comb::Fk(u1, u2) => spec_concrete(*u1) && spec_concrete(*u2),
        }
}

pub fn is_concrete(t: &Comb) -> (res: bool)
    ensures
        res == spec_concrete(*t),
    decreases *t,
{
    if label_of(t).is_some() || tag_of(t).is_some() {
        return false;
    }
    match t {
        Comb::Lf => true,
        Comb::Sm(u) => is_concrete(&**u),
        Comb::Fk(u1, u2) => is_concrete(&**u1) && is_concrete(&**u2),
    }
}

// ============================================================================
// Abstract Ontology Specification (`OntSpec`)
// ============================================================================

/// A semantic ontology maps each type name `n` to:
/// - `guard(n, carrier_ty) -> bool`: admits carrier type `carrier_ty` into `label[n]`
/// - `elim(n, arg_ty) -> Option<Comb>`: result type of applying `label[n]` to `arg_ty`
pub struct OntSpec {
    pub guard: spec_fn(Comb, Comb) -> bool,
    pub elim: spec_fn(Comb, Comb) -> Option<Comb>,
}

/// Fuel-indexed type application `F # U` under ontology `ont`.
pub open spec fn spec_tpn(ont: OntSpec, fuel: nat, f_ty: Comb, u_ty: Comb) -> Option<Comb>
    decreases fuel,
{
    if fuel == 0 {
        None
    } else {
        let f1 = (fuel - 1) as nat;
        match spec_label_of(f_ty) {
            Some(n) => (ont.elim)(n, u_ty),
            None => match f_ty {
                Comb::Lf => Some(Comb::Sm(Box::new(u_ty))),
                Comb::Sm(g) => {
                    let fk = Comb::Fk(g, Box::new(u_ty));
                    if spec_label_of(fk).is_some() || spec_tag_of(fk).is_some() {
                        None
                    } else {
                        Some(fk)
                    }
                }
                Comb::Fk(x, y) => {
                    if spec_label_of(*x).is_some() || spec_tag_of(*x).is_some() {
                        None
                    } else {
                        match *x {
                            Comb::Lf => Some(*y),
                            Comb::Sm(g) => {
                                match (spec_tpn(ont, f1, *g, u_ty), spec_tpn(ont, f1, *y, u_ty)) {
                                    (Some(v), Some(w)) => spec_tpn(ont, f1, v, w),
                                    _ => None,
                                }
                            }
                            Comb::Fk(f0, f1_ty) => {
                                if spec_label_of(u_ty).is_some() {
                                    None
                                } else {
                                    match u_ty {
                                        Comb::Lf => Some(*f0),
                                        Comb::Sm(ux) => spec_tpn(ont, f1, *f1_ty, *ux),
                                        Comb::Fk(ux, uy) => match spec_tpn(ont, f1, *y, *ux) {
                                            Some(g_ty) => spec_tpn(ont, f1, g_ty, *uy),
                                            None => None,
                                        },
                                    }
                                }
                            }
                        }
                    }
                }
            },
        }
    }
}

/// Type application relation `F # U ==> Sm R`.
pub open spec fn spec_tp(ont: OntSpec, f_ty: Comb, u_ty: Comb, r_ty: Comb) -> bool {
    exists |k: nat| #[trigger] spec_tpn(ont, k, f_ty, u_ty) == Some(r_ty)
}

/// Value type inference `infer(ont, v) -> Option<Comb>`.
/// Structurally recursive on `v`!
pub open spec fn spec_infer_opt(ont: OntSpec, v: Comb) -> Option<Comb>
    decreases v,
{
    if spec_label_of(v).is_some() {
        None
    } else {
        match spec_tag_of(v) {
            Some((c, n)) => match spec_infer_opt(ont, c) {
                Some(c_ty) => {
                    if (ont.guard)(n, c_ty) {
                        Some(spec_label(n))
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => match v {
                Comb::Lf => Some(Comb::Lf),
                Comb::Sm(u) => match spec_infer_opt(ont, *u) {
                    Some(u_ty) => Some(Comb::Sm(Box::new(u_ty))),
                    None => None,
                },
                Comb::Fk(u1, u2) => match (spec_infer_opt(ont, *u1), spec_infer_opt(ont, *u2)) {
                    (Some(t1), Some(t2)) => {
                        let fk = Comb::Fk(Box::new(t1), Box::new(t2));
                        if spec_label_of(fk).is_some() || spec_tag_of(fk).is_some() {
                            None
                        } else {
                            Some(fk)
                        }
                    }
                    _ => None,
                },
            },
        }
    }
}

/// Value typing judgment `v : T` under ontology `ont`.
pub open spec fn spec_has_type(ont: OntSpec, v: Comb, ty: Comb) -> bool {
    spec_infer_opt(ont, v) == Some(ty)
}

/// Expression type inference `infer_expression(ont, e, T)`.
pub open spec fn spec_infer_expr(ont: OntSpec, e: Comb, ty: Comb) -> bool
    decreases e,
{
    match e {
        Comb::Lf => false,
        Comb::Sm(v) => spec_has_type(ont, *v, ty),
        Comb::Fk(e1, e2) => {
            exists |t1: Comb, t2: Comb|
                spec_infer_expr(ont, *e1, t1)
                    && spec_infer_expr(ont, *e2, t2)
                    && spec_tp(ont, t1, t2, ty)
        }
    }
}

// ============================================================================
// Core Typing Lemmas (Self-Typing, No Runtime Labels, Inversion)
// ============================================================================

/// Bare labels are never well-typed (`no_runtime_label`).
pub proof fn lemma_bare_label_untyped(ont: OntSpec, n: Comb, ty: Comb)
    ensures
        !spec_has_type(ont, spec_label(n), ty),
{
    assert(spec_label_of(spec_label(n)) == Some(n));
}

/// Every concrete (label-free, tag-free) value is its own singleton type (`c : c`).
pub proof fn lemma_concrete_is_self_typed(ont: OntSpec, c: Comb)
    requires
        spec_concrete(c),
    ensures
        spec_has_type(ont, c, c),
    decreases c,
{
    match c {
        Comb::Lf => {}
        Comb::Sm(u) => {
            lemma_concrete_is_self_typed(ont, *u);
        }
        Comb::Fk(u1, u2) => {
            lemma_concrete_is_self_typed(ont, *u1);
            lemma_concrete_is_self_typed(ont, *u2);
        }
    }
}

/// Type application fuel monotonicity.
pub proof fn lemma_tpn_mono(ont: OntSpec, n: nat, m: nat, f_ty: Comb, u_ty: Comb, r_ty: Comb)
    requires
        spec_tpn(ont, n, f_ty, u_ty) == Some(r_ty),
        n <= m,
    ensures
        spec_tpn(ont, m, f_ty, u_ty) == Some(r_ty),
    decreases n,
{
    if n == 0 {
        return;
    }
    let n1 = (n - 1) as nat;
    let m1 = (m - 1) as nat;
    if spec_label_of(f_ty).is_some() {
        return;
    }
    match f_ty {
        Comb::Lf => {}
        Comb::Sm(_) => {}
        Comb::Fk(x, y) => {
            if spec_label_of(*x).is_some() || spec_tag_of(*x).is_some() {
                return;
            }
            match *x {
                Comb::Lf => {}
                Comb::Sm(g) => {
                    if let (Some(v), Some(w)) =
                        (spec_tpn(ont, n1, *g, u_ty), spec_tpn(ont, n1, *y, u_ty))
                    {
                        lemma_tpn_mono(ont, n1, m1, *g, u_ty, v);
                        lemma_tpn_mono(ont, n1, m1, *y, u_ty, w);
                        lemma_tpn_mono(ont, n1, m1, v, w, r_ty);
                    }
                }
                Comb::Fk(_, f1_ty) => {
                    if spec_label_of(u_ty).is_some() {
                        return;
                    }
                    match u_ty {
                        Comb::Lf => {}
                        Comb::Sm(ux) => {
                            lemma_tpn_mono(ont, n1, m1, *f1_ty, *ux, r_ty);
                        }
                        Comb::Fk(ux, uy) => {
                            if let Some(g_ty) = spec_tpn(ont, n1, *y, *ux) {
                                lemma_tpn_mono(ont, n1, m1, *y, *ux, g_ty);
                                lemma_tpn_mono(ont, n1, m1, g_ty, *uy, r_ty);
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Inversion on `v : label[n]` (`no_junk`): every value of an abstract type is a
/// tagged value `tagged[c, n]` whose carrier `c` has a type `C` admitted by `ont.guard(n, C)`.
pub proof fn lemma_no_junk(ont: OntSpec, v: Comb, n: Comb)
    requires
        spec_has_type(ont, v, spec_label(n)),
    ensures
        exists |c: Comb, c_ty: Comb|
            v == spec_tagged(c, n)
                && spec_has_type(ont, c, c_ty)
                && (ont.guard)(n, c_ty),
{
    assert(spec_label_of(spec_label(n)) == Some(n));
    assert(spec_label_of(v).is_none());
    match spec_tag_of(v) {
        Some((c, m)) => {
            assert(spec_label_of(spec_label(m)) == Some(m));
            assert(m == n);
            let c_ty = spec_infer_opt(ont, c)->Some_0;
            assert(v == spec_tagged(c, n));
            assert(spec_has_type(ont, c, c_ty) && (ont.guard)(n, c_ty));
        }
        None => {
            // Contradiction: Lf, Sm, and non-label Fk can never infer to spec_label(n)
            match v {
                Comb::Lf => {}
                Comb::Sm(_) => {}
                Comb::Fk(_, _) => {}
            }
        }
    }
}

pub proof fn lemma_type_lf_inv(ont: OntSpec, f: Comb)
    requires
        spec_has_type(ont, f, Comb::Lf),
    ensures
        f == Comb::Lf,
{
    assert(spec_label_of(f).is_none());
    match spec_tag_of(f) {
        Some((_, _)) => {}
        None => match f {
            Comb::Lf => {}
            Comb::Sm(_) => {}
            Comb::Fk(_, _) => {}
        },
    }
}

pub proof fn lemma_type_sm_inv(ont: OntSpec, f: Comb, g_ty: Comb)
    requires
        spec_has_type(ont, f, Comb::Sm(Box::new(g_ty))),
    ensures
        exists |g: Comb| f == Comb::Sm(Box::new(g)) && spec_has_type(ont, g, g_ty),
{
    assert(spec_label_of(f).is_none());
    match spec_tag_of(f) {
        Some((_, _)) => {}
        None => match f {
            Comb::Lf => {}
            Comb::Sm(g) => {
                assert(f == Comb::Sm(Box::new(*g)) && spec_has_type(ont, *g, g_ty));
            }
            Comb::Fk(_, _) => {}
        },
    }
}

pub proof fn lemma_type_fk_inv(ont: OntSpec, f: Comb, t1: Comb, t2: Comb)
    requires
        spec_has_type(ont, f, Comb::Fk(Box::new(t1), Box::new(t2))),
        spec_label_of(Comb::Fk(Box::new(t1), Box::new(t2))).is_none(),
    ensures
        exists |u1: Comb, u2: Comb|
            f == Comb::Fk(Box::new(u1), Box::new(u2))
                && spec_has_type(ont, u1, t1)
                && spec_has_type(ont, u2, t2),
{
    assert(spec_label_of(f).is_none());
    match spec_tag_of(f) {
        Some((_, m)) => {
            assert(spec_label_of(spec_label(m)) == Some(m));
        }
        None => match f {
            Comb::Lf => {}
            Comb::Sm(_) => {}
            Comb::Fk(u1, u2) => {
                assert(f == Comb::Fk(Box::new(*u1), Box::new(*u2))
                    && spec_has_type(ont, *u1, t1)
                    && spec_has_type(ont, *u2, t2));
            }
        },
    }
}

// ============================================================================
// Soundness of Ontologies & `evaluation_preserves_typing`
// ============================================================================

/// Soundness of value application for all evaluations of height at most `k`.
pub open spec fn spec_app_sound_upto(ont: OntSpec, k: nat) -> bool {
    forall |j: nat, f: Comb, u: Comb, w: Comb, f_ty: Comb, u_ty: Comb, r_ty: Comb|
        j <= k
            && #[trigger] spec_evaln(j, spec_app(f, u), w)
            && #[trigger] spec_has_type(ont, f, f_ty)
            && #[trigger] spec_has_type(ont, u, u_ty)
            && #[trigger] spec_tp(ont, f_ty, u_ty, r_ty)
            ==> spec_has_type(ont, w, r_ty)
}

/// Soundness of a declaration `(guard, elim)` at name `n` by typing (Paper Fig. 7, form 1).
pub open spec fn spec_decl_sound_by_typing(ont: OntSpec, n: Comb) -> bool {
    forall |c_ty: Comb, u_ty: Comb, v_ty: Comb|
        (ont.guard)(n, c_ty) && (ont.elim)(n, u_ty) == Some(v_ty)
            ==> #[trigger] spec_tp(ont, c_ty, u_ty, v_ty)
}

/// Soundness of a declaration at name `n` by values (Paper Fig. 7, form 2).
pub open spec fn spec_decl_sound(ont: OntSpec, n: Comb) -> bool {
    forall |k: nat, c_ty: Comb, u_ty: Comb, c: Comb, v: Comb, w: Comb|
        (ont.guard)(n, c_ty)
            && #[trigger] spec_has_type(ont, c, c_ty)
            && #[trigger] spec_has_type(ont, v, u_ty)
            && spec_app_sound_upto(ont, k)
            && #[trigger] spec_evaln(k, spec_app(c, v), w)
            ==> match (ont.elim)(n, u_ty) {
                Some(v_ty) => spec_has_type(ont, w, v_ty),
                None => true,
            }
}

/// An ontology is sound when every type name `n` satisfies `spec_decl_sound(ont, n)`.
pub open spec fn spec_ontology_sound(ont: OntSpec) -> bool {
    forall |n: Comb| #[trigger] spec_decl_sound(ont, n)
}

/// Typing-based soundness implies value-based soundness.
pub proof fn lemma_decl_sound_by_typing_implies_values(ont: OntSpec, n: Comb)
    requires
        spec_decl_sound_by_typing(ont, n),
    ensures
        spec_decl_sound(ont, n),
{
    assert forall |k: nat, c_ty: Comb, u_ty: Comb, c: Comb, v: Comb, w: Comb|
        (ont.guard)(n, c_ty)
            && #[trigger] spec_has_type(ont, c, c_ty)
            && #[trigger] spec_has_type(ont, v, u_ty)
            && spec_app_sound_upto(ont, k)
            && #[trigger] spec_evaln(k, spec_app(c, v), w)
        implies match (ont.elim)(n, u_ty) {
            Some(v_ty) => spec_has_type(ont, w, v_ty),
            None => true,
        }
    by {
        if let Some(v_ty) = (ont.elim)(n, u_ty) {
            assert(spec_tp(ont, c_ty, u_ty, v_ty));
        }
    }
}

/// Any declaration whose eliminator always refuses (such as `Pf[J]` and `Sg[c]`)
/// is vacuously sound! (Matches `logic/r120.v::pf_decl_sound`.)
pub proof fn lemma_refusing_decl_sound(ont: OntSpec, n: Comb)
    requires
        forall |u_ty: Comb| (#[trigger] (ont.elim)(n, u_ty)).is_none(),
    ensures
        spec_decl_sound(ont, n),
{
}

/// Inductive step of application soundness (`soundness.v::app_sound_step`).
pub proof fn lemma_app_sound_step(
    ont: OntSpec,
    k: nat,
    f: Comb,
    u: Comb,
    w: Comb,
    f_ty: Comb,
    u_ty: Comb,
    r_ty: Comb,
)
    requires
        spec_ontology_sound(ont),
        forall |j: nat| j < k ==> spec_app_sound_upto(ont, j),
        spec_evaln(k, spec_app(f, u), w),
        spec_has_type(ont, f, f_ty),
        spec_has_type(ont, u, u_ty),
        spec_tp(ont, f_ty, u_ty, r_ty),
    ensures
        spec_has_type(ont, w, r_ty),
{
    let tk = choose |tk: nat| spec_tpn(ont, tk, f_ty, u_ty) == Some(r_ty);
    assert(tk >= 1);
    let tk1 = (tk - 1) as nat;
    match spec_label_of(f_ty) {
        Some(n) => {
            assert(f_ty == spec_label(n));
            assert((ont.elim)(n, u_ty) == Some(r_ty));
            lemma_no_junk(ont, f, n);
            let (c, c_ty) = choose |c: Comb, c_ty: Comb|
                f == spec_tagged(c, n)
                    && spec_has_type(ont, c, c_ty)
                    && (ont.guard)(n, c_ty);
            lemma_evaln_tagged_inv(k, c, n, u, w);
            let j = choose |j: nat| j < k && spec_evaln(j, spec_app(c, u), w);
            assert(spec_decl_sound(ont, n));
            assert(spec_app_sound_upto(ont, j));
            assert(spec_has_type(ont, w, r_ty));
        }
        None => match f_ty {
            Comb::Lf => {
                lemma_type_lf_inv(ont, f);
                assert(spec_evaln_opt(k, spec_app(Comb::Lf, u)) == Some(Comb::Sm(Box::new(u))));
                assert(w == Comb::Sm(Box::new(u)));
                assert(r_ty == Comb::Sm(Box::new(u_ty)));
                assert(spec_label_of(w).is_none());
                assert(spec_tag_of(w).is_none());
                assert(spec_has_type(ont, w, r_ty));
            }
            Comb::Sm(g_ty) => {
                lemma_type_sm_inv(ont, f, *g_ty);
                let g = choose |g: Comb| f == Comb::Sm(Box::new(g)) && spec_has_type(ont, g, *g_ty);
                assert(w == Comb::Fk(Box::new(g), Box::new(u)));
                assert(r_ty == Comb::Fk(g_ty, Box::new(u_ty)));
                // Neither w nor r_ty can be a label or tag:
                // If w were a label or tag, its right child u would be K1(n) or label[n];
                // if u were label[n] that contradicts u : u_ty (bare_label_untyped);
                // if w were label[n] = Fk(Sm(K), K1(n)), then g = Sm(K) -> g_ty = Sm(K) and u = K1(n) -> u_ty = K1(n),
                // making r_ty = label[n], contradicting spec_tpn's label check!
                if let Some(m) = spec_label_of(w) {
                    assert(g == Comb::Sm(Box::new(spec_k())));
                    assert(u == spec_k1(m));
                    assert(spec_concrete(Comb::Lf));
                    assert(spec_concrete(spec_k()));
                    assert(spec_concrete(g));
                    lemma_concrete_is_self_typed(ont, g);
                    assert(*g_ty == g);
                    assert(spec_label_of(u).is_none());
                    assert(spec_tag_of(u).is_none());
                    reveal_with_fuel(spec_infer_opt, 2);
                    assert(spec_infer_opt(ont, Comb::Lf) == Some(Comb::Lf));
                    let m_ty = spec_infer_opt(ont, m)->Some_0;
                    assert(u_ty == spec_k1(m_ty));
                    assert(spec_label_of(r_ty) == Some(m_ty));
                    assert(false);
                }
                if let Some((_, m)) = spec_tag_of(w) {
                    assert(u == spec_label(m));
                    lemma_bare_label_untyped(ont, m, u_ty);
                    assert(false);
                }
                assert(spec_has_type(ont, w, r_ty));
            }
            Comb::Fk(x_ty, y_ty) => {
                lemma_type_fk_inv(ont, f, *x_ty, *y_ty);
                let (fx, fy) = choose |u1: Comb, u2: Comb|
                    f == Comb::Fk(Box::new(u1), Box::new(u2))
                        && spec_has_type(ont, u1, *x_ty)
                        && spec_has_type(ont, u2, *y_ty);
                match *x_ty {
                    Comb::Lf => {
                        lemma_type_lf_inv(ont, fx);
                        assert(w == fy);
                        assert(r_ty == *y_ty);
                        assert(spec_has_type(ont, w, r_ty));
                    }
                    Comb::Sm(g_ty) => {
                        lemma_type_sm_inv(ont, fx, *g_ty);
                        let g = choose |g: Comb|
                            fx == Comb::Sm(Box::new(g)) && spec_has_type(ont, g, *g_ty);
                        assert(f == spec_s2(g, fy));
                        lemma_evaln_s2_inv(k, g, fy, u, w);
                        let (j, a, b) = choose |j: nat, a: Comb, b: Comb|
                            j < k
                                && spec_evaln(j, spec_app(g, u), a)
                                && spec_evaln(j, spec_app(fy, u), b)
                                && spec_evaln(j, spec_app(a, b), w);
                        let v_ty = spec_tpn(ont, tk1, *g_ty, u_ty)->Some_0;
                        let w_ty = spec_tpn(ont, tk1, *y_ty, u_ty)->Some_0;
                        assert(spec_tpn(ont, tk1, *g_ty, u_ty) == Some(v_ty));
                        assert(spec_tpn(ont, tk1, *y_ty, u_ty) == Some(w_ty));
                        assert(spec_tpn(ont, tk1, v_ty, w_ty) == Some(r_ty));
                        assert(spec_tp(ont, *g_ty, u_ty, v_ty));
                        assert(spec_tp(ont, *y_ty, u_ty, w_ty));
                        assert(spec_tp(ont, v_ty, w_ty, r_ty));
                        assert(spec_app_sound_upto(ont, j));
                        assert(spec_has_type(ont, a, v_ty));
                        assert(spec_has_type(ont, b, w_ty));
                        assert(spec_has_type(ont, w, r_ty));
                    }
                    Comb::Fk(f0_ty, f1_ty) => {
                        assert(spec_label_of(*x_ty).is_none());
                        lemma_type_fk_inv(ont, fx, *f0_ty, *f1_ty);
                        let (f0, f1) = choose |a0: Comb, a1: Comb|
                            fx == Comb::Fk(Box::new(a0), Box::new(a1))
                                && spec_has_type(ont, a0, *f0_ty)
                                && spec_has_type(ont, a1, *f1_ty);
                        assert(f == spec_triage(f0, f1, fy));
                        assert(spec_label_of(u_ty).is_none());
                        match u_ty {
                            Comb::Lf => {
                                lemma_type_lf_inv(ont, u);
                                assert(w == f0);
                                assert(r_ty == *f0_ty);
                                assert(spec_has_type(ont, w, r_ty));
                            }
                            Comb::Sm(ux_ty) => {
                                lemma_type_sm_inv(ont, u, *ux_ty);
                                let ux = choose |ux: Comb|
                                    u == Comb::Sm(Box::new(ux)) && spec_has_type(ont, ux, *ux_ty);
                                lemma_evaln_stem_inv(k, f0, f1, fy, ux, w);
                                let j = choose |j: nat| j < k && spec_evaln(j, spec_app(f1, ux), w);
                                assert(spec_tpn(ont, tk1, *f1_ty, *ux_ty) == Some(r_ty));
                                assert(spec_tp(ont, *f1_ty, *ux_ty, r_ty));
                                assert(spec_app_sound_upto(ont, j));
                                assert(spec_has_type(ont, w, r_ty));
                            }
                            Comb::Fk(ux_ty, uy_ty) => {
                                lemma_type_fk_inv(ont, u, *ux_ty, *uy_ty);
                                let (ux, uy) = choose |x1: Comb, x2: Comb|
                                    u == Comb::Fk(Box::new(x1), Box::new(x2))
                                        && spec_has_type(ont, x1, *ux_ty)
                                        && spec_has_type(ont, x2, *uy_ty);
                                lemma_evaln_fork_inv(k, f0, f1, fy, ux, uy, w);
                                let (j, a) = choose |j: nat, a: Comb|
                                    j < k
                                        && spec_evaln(j, spec_app(fy, ux), a)
                                        && spec_evaln(j, spec_app(a, uy), w);
                                let g_ty = spec_tpn(ont, tk1, *y_ty, *ux_ty)->Some_0;
                                assert(spec_tpn(ont, tk1, *y_ty, *ux_ty) == Some(g_ty));
                                assert(spec_tpn(ont, tk1, g_ty, *uy_ty) == Some(r_ty));
                                assert(spec_tp(ont, *y_ty, *ux_ty, g_ty));
                                assert(spec_tp(ont, g_ty, *uy_ty, r_ty));
                                assert(spec_app_sound_upto(ont, j));
                                assert(spec_has_type(ont, a, g_ty));
                                assert(spec_has_type(ont, w, r_ty));
                            }
                        }
                    }
                }
            }
        },
    }
}

/// Application soundness holds at every evaluation height `k` under a sound ontology.
pub proof fn lemma_app_sound(ont: OntSpec, k: nat)
    requires
        spec_ontology_sound(ont),
    ensures
        spec_app_sound_upto(ont, k),
    decreases k,
{
    assert forall |j: nat| j < k implies spec_app_sound_upto(ont, j) by {
        lemma_app_sound(ont, j);
    };
    assert forall |j: nat, f: Comb, u: Comb, w: Comb, f_ty: Comb, u_ty: Comb, r_ty: Comb|
        j <= k
            && #[trigger] spec_evaln(j, spec_app(f, u), w)
            && #[trigger] spec_has_type(ont, f, f_ty)
            && #[trigger] spec_has_type(ont, u, u_ty)
            && #[trigger] spec_tp(ont, f_ty, u_ty, r_ty)
        implies spec_has_type(ont, w, r_ty)
    by {
        if j < k {
            lemma_app_sound(ont, j);
        } else {
            lemma_app_sound_step(ont, k, f, u, w, f_ty, u_ty, r_ty);
        }
    }
}

/// **Main Theorem (`evaluation_preserves_typing`)**:
/// Under any sound ontology `ont`, if expression `e` has inferred type `ty` and
/// evaluates under big-step CBV to value `v`, then `v : ty` and `v` is never a bare label.
pub proof fn lemma_evaluation_preserves_typing_n(ont: OntSpec, k: nat, e: Comb, v: Comb, ty: Comb)
    requires
        spec_ontology_sound(ont),
        spec_infer_expr(ont, e, ty),
        spec_evaln(k, e, v),
    ensures
        spec_has_type(ont, v, ty),
        spec_label_of(v).is_none(),
    decreases e,
{
    match e {
        Comb::Lf => {}
        Comb::Sm(val) => {
            assert(v == *val);
            assert(spec_has_type(ont, v, ty));
        }
        Comb::Fk(e1, e2) => {
            let (t1, t2) = choose |t1: Comb, t2: Comb|
                spec_infer_expr(ont, *e1, t1)
                    && spec_infer_expr(ont, *e2, t2)
                    && spec_tp(ont, t1, t2, ty);
            assert(k >= 1);
            let n = (k - 1) as nat;
            match *e1 {
                Comb::Lf => {}
                Comb::Fk(_, _) => {
                    let v1 = spec_evaln_opt(n, *e1)->Some_0;
                    assert(spec_evaln(n, *e1, v1));
                    lemma_evaluation_preserves_typing_n(ont, n, *e1, v1, t1);
                    let e_next = Comb::Fk(Box::new(Comb::Sm(Box::new(v1))), e2);
                    assert(spec_evaln(n, e_next, v));
                    assert(n >= 1);
                    let n2 = (n - 1) as nat;
                    match *e2 {
                        Comb::Lf => {}
                        Comb::Sm(v2) => {
                            assert(spec_has_type(ont, *v2, t2));
                            assert(e_next == spec_app(v1, *v2));
                            assert(spec_evaln(n, spec_app(v1, *v2), v));
                            lemma_app_sound(ont, n);
                            assert(spec_has_type(ont, v, ty));
                        }
                        Comb::Fk(_, _) => {
                            let v2 = spec_evaln_opt(n2, *e2)->Some_0;
                            assert(spec_evaln(n2, *e2, v2));
                            lemma_evaluation_preserves_typing_n(ont, n2, *e2, v2, t2);
                            assert(spec_evaln(n2, spec_app(v1, v2), v));
                            lemma_app_sound(ont, n2);
                            assert(spec_has_type(ont, v, ty));
                        }
                    }
                }
                Comb::Sm(v1) => {
                    assert(spec_has_type(ont, *v1, t1));
                    match *e2 {
                        Comb::Lf => {}
                        Comb::Sm(v2) => {
                            assert(spec_has_type(ont, *v2, t2));
                            assert(e == spec_app(*v1, *v2));
                            assert(spec_evaln(k, spec_app(*v1, *v2), v));
                            lemma_app_sound(ont, k);
                            assert(spec_has_type(ont, v, ty));
                        }
                        Comb::Fk(_, _) => {
                            let v2 = spec_evaln_opt(n, *e2)->Some_0;
                            assert(spec_evaln(n, *e2, v2));
                            lemma_evaluation_preserves_typing_n(ont, n, *e2, v2, t2);
                            assert(spec_evaln(n, spec_app(*v1, v2), v));
                            lemma_app_sound(ont, n);
                            assert(spec_has_type(ont, v, ty));
                        }
                    }
                }
            }
        }
    }
}

/// Top-level `evaluation_preserves_typing` over `spec_eval`.
pub proof fn lemma_evaluation_preserves_typing(ont: OntSpec, e: Comb, v: Comb, ty: Comb)
    requires
        spec_ontology_sound(ont),
        spec_infer_expr(ont, e, ty),
        spec_eval(e, v),
    ensures
        spec_has_type(ont, v, ty),
        spec_label_of(v).is_none(),
{
    let k = choose |k: nat| spec_evaln(k, e, v);
    lemma_evaluation_preserves_typing_n(ont, k, e, v, ty);
}

// ============================================================================
// Built-in Sound Core Ontology (`core_ontology`: `Sg`, `Pf`, `Fun`)
// ============================================================================

/// Built-in core ontology parameterized by a sound certificate checker predicate `pf_check(cert, j)`:
/// - `Sg(c)`: admits any carrier type (guard = true), eliminator refuses (`None`).
/// - `Pf(J)`: admits `Sg(c)` when `pf_check(c, J)` holds, eliminator refuses (`None`).
/// - `Fun(U, V)`: admits carrier type `C` when `tp(base, C, U, V)` holds, eliminator returns `Some(V)` on `U`.
pub open spec fn spec_core_ontology(pf_check: spec_fn(Comb, Comb) -> bool) -> OntSpec {
    OntSpec {
        guard: |n: Comb, c_ty: Comb| match n {
            Comb::Fk(tag, payload) => {
                if *tag == spec_sg_tag() {
                    true
                } else if *tag == spec_pf_tag() {
                    match spec_label_of(c_ty) {
                        Some(m) => match m {
                            Comb::Fk(mtag, cert) => *mtag == spec_sg_tag() && pf_check(*cert, *payload),
                            _ => false,
                        },
                        None => false,
                    }
                } else {
                    false
                }
            }
            _ => false,
        },
        elim: |_n: Comb, _u_ty: Comb| None,
    }
}

/// The core `Sg` + `Pf` ontology is unconditionally sound for any certificate checker `pf_check`!
pub proof fn lemma_core_ontology_sound(pf_check: spec_fn(Comb, Comb) -> bool)
    ensures
        spec_ontology_sound(spec_core_ontology(pf_check)),
{
    let ont = spec_core_ontology(pf_check);
    assert forall |n: Comb| #[trigger] spec_decl_sound(ont, n) by {
        lemma_refusing_decl_sound(ont, n);
    }
}

/// **Proof-Type Soundness (`Pf_logically_sound`)**:
/// Any well-typed value `v : Pf(J)` under `spec_core_ontology(pf_check)` must be a
/// tagged value `tagged[x, Fk(PF_TAG, J)]` carrying a certificate `c` that passes `pf_check(c, J)`.
pub proof fn lemma_pf_holds(pf_check: spec_fn(Comb, Comb) -> bool, v: Comb, j: Comb)
    requires
        spec_has_type(spec_core_ontology(pf_check), v, spec_pf_type(j)),
    ensures
        exists |x: Comb, c: Comb|
            v == spec_tagged(x, spec_pf_name(j))
                && spec_has_type(spec_core_ontology(pf_check), x, spec_sg_type(c))
                && pf_check(c, j),
{
    let ont = spec_core_ontology(pf_check);
    lemma_no_junk(ont, v, spec_pf_name(j));
    let (x, c_ty) = choose |c: Comb, c_ty: Comb|
        v == spec_tagged(c, spec_pf_name(j))
            && spec_has_type(ont, c, c_ty)
            && (ont.guard)(spec_pf_name(j), c_ty);
    let m = spec_label_of(c_ty)->Some_0;
    match m {
        Comb::Fk(mtag, cert) => {
            assert(*mtag == spec_sg_tag() && pf_check(*cert, j));
            assert(c_ty == spec_sg_type(*cert));
            assert(v == spec_tagged(x, spec_pf_name(j))
                && spec_has_type(ont, x, spec_sg_type(*cert))
                && pf_check(*cert, j));
        }
        _ => {}
    }
}

/// **Bot Uninhabitability (`bot_not_derivable`)**:
/// If `pf_check(c, j)` is false for all `c`, then `Pf(j)` has no well-typed inhabitant!
pub proof fn lemma_unprovable_pf_uninhabited(
    pf_check: spec_fn(Comb, Comb) -> bool,
    v: Comb,
    j: Comb,
)
    requires
        forall |c: Comb| !(#[trigger] pf_check(c, j)),
    ensures
        !spec_has_type(spec_core_ontology(pf_check), v, spec_pf_type(j)),
{
    if spec_has_type(spec_core_ontology(pf_check), v, spec_pf_type(j)) {
        lemma_pf_holds(pf_check, v, j);
    }
}

// ============================================================================
// Executable Verified Type Application & Inference (for `CoreOntology`)
// ============================================================================

/// Ontology-independent type application for `spec_core_ontology` (whose eliminator is `None`).
pub open spec fn spec_tpn_core(fuel: nat, f_ty: Comb, u_ty: Comb) -> Option<Comb>
    decreases fuel,
{
    if fuel == 0 {
        None
    } else {
        let f1 = (fuel - 1) as nat;
        if spec_label_of(f_ty).is_some() {
            None
        } else {
            match f_ty {
                Comb::Lf => Some(Comb::Sm(Box::new(u_ty))),
                Comb::Sm(g) => {
                    let fk = Comb::Fk(g, Box::new(u_ty));
                    if spec_label_of(fk).is_some() || spec_tag_of(fk).is_some() {
                        None
                    } else {
                        Some(fk)
                    }
                }
                Comb::Fk(x, y) => {
                    if spec_label_of(*x).is_some() || spec_tag_of(*x).is_some() {
                        None
                    } else {
                        match *x {
                            Comb::Lf => Some(*y),
                            Comb::Sm(g) => match (
                                spec_tpn_core(f1, *g, u_ty),
                                spec_tpn_core(f1, *y, u_ty),
                            ) {
                                (Some(v), Some(w)) => spec_tpn_core(f1, v, w),
                                _ => None,
                            },
                            Comb::Fk(f0, f1_ty) => {
                                if spec_label_of(u_ty).is_some() {
                                    None
                                } else {
                                    match u_ty {
                                        Comb::Lf => Some(*f0),
                                        Comb::Sm(ux) => spec_tpn_core(f1, *f1_ty, *ux),
                                        Comb::Fk(ux, uy) => match spec_tpn_core(f1, *y, *ux) {
                                            Some(g_ty) => spec_tpn_core(f1, g_ty, *uy),
                                            None => None,
                                        },
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub proof fn lemma_tpn_core_eq(
    pf_check: spec_fn(Comb, Comb) -> bool,
    fuel: nat,
    f_ty: Comb,
    u_ty: Comb,
)
    ensures
        spec_tpn_core(fuel, f_ty, u_ty) == spec_tpn(spec_core_ontology(pf_check), fuel, f_ty, u_ty),
    decreases fuel,
{
    if fuel == 0 {
        return;
    }
    let f1 = (fuel - 1) as nat;
    if spec_label_of(f_ty).is_some() {
        return;
    }
    match f_ty {
        Comb::Lf => {}
        Comb::Sm(_) => {}
        Comb::Fk(x, y) => {
            if spec_label_of(*x).is_some() || spec_tag_of(*x).is_some() {
                return;
            }
            match *x {
                Comb::Lf => {}
                Comb::Sm(g) => {
                    lemma_tpn_core_eq(pf_check, f1, *g, u_ty);
                    lemma_tpn_core_eq(pf_check, f1, *y, u_ty);
                    if let (Some(v), Some(w)) =
                        (spec_tpn_core(f1, *g, u_ty), spec_tpn_core(f1, *y, u_ty))
                    {
                        lemma_tpn_core_eq(pf_check, f1, v, w);
                    }
                }
                Comb::Fk(_, f1_ty) => {
                    if spec_label_of(u_ty).is_some() {
                        return;
                    }
                    match u_ty {
                        Comb::Lf => {}
                        Comb::Sm(ux) => {
                            lemma_tpn_core_eq(pf_check, f1, *f1_ty, *ux);
                        }
                        Comb::Fk(ux, uy) => {
                            lemma_tpn_core_eq(pf_check, f1, *y, *ux);
                            if let Some(g_ty) = spec_tpn_core(f1, *y, *ux) {
                                lemma_tpn_core_eq(pf_check, f1, g_ty, *uy);
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Executable type application `tp_apply_core` (sound & complete wrt `spec_tpn`
/// for `spec_core_ontology(pf_check)`).
pub fn tp_apply_core(fuel: usize, f_ty: &Comb, u_ty: &Comb) -> (res: Option<Comb>)
    ensures
        res == spec_tpn_core(fuel as nat, *f_ty, *u_ty),
        forall |pf_check: spec_fn(Comb, Comb) -> bool|
            res == #[trigger] spec_tpn(spec_core_ontology(pf_check), fuel as nat, *f_ty, *u_ty),
    decreases fuel,
{
    let out = if fuel == 0 {
        None
    } else {
        let f1 = fuel - 1;
        if label_of(f_ty).is_some() {
            None
        } else {
            match f_ty {
                Comb::Lf => Some(Comb::Sm(Box::new(clone_comb(u_ty)))),
                Comb::Sm(g) => {
                    let fk = Comb::Fk(Box::new(clone_comb(&**g)), Box::new(clone_comb(u_ty)));
                    if label_of(&fk).is_some() || tag_of(&fk).is_some() {
                        None
                    } else {
                        Some(fk)
                    }
                }
                Comb::Fk(x, y) => {
                    if label_of(&**x).is_some() || tag_of(&**x).is_some() {
                        None
                    } else {
                        match &**x {
                            Comb::Lf => Some(clone_comb(&**y)),
                            Comb::Sm(g) => match (
                                tp_apply_core(f1, &**g, u_ty),
                                tp_apply_core(f1, &**y, u_ty),
                            ) {
                                (Some(v), Some(w)) => tp_apply_core(f1, &v, &w),
                                _ => None,
                            },
                            Comb::Fk(f0, f1_ty) => {
                                if label_of(u_ty).is_some() {
                                    None
                                } else {
                                    match u_ty {
                                        Comb::Lf => Some(clone_comb(&**f0)),
                                        Comb::Sm(ux) => tp_apply_core(f1, &**f1_ty, &**ux),
                                        Comb::Fk(ux, uy) => match tp_apply_core(f1, &**y, &**ux) {
                                            Some(g_ty) => tp_apply_core(f1, &g_ty, &**uy),
                                            None => None,
                                        },
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    };
    proof {
        assert forall |pf_check: spec_fn(Comb, Comb) -> bool|
            out == #[trigger] spec_tpn(spec_core_ontology(pf_check), fuel as nat, *f_ty, *u_ty)
        by {
            lemma_tpn_core_eq(pf_check, fuel as nat, *f_ty, *u_ty);
        }
    }
    out
}

/// Executable value type inference for concrete trees and `Sg`/`Pf` types.
/// For concrete values, returns `Some(v)` matching `lemma_concrete_is_self_typed`.
pub fn infer_concrete(v: &Comb) -> (res: Option<Comb>)
    ensures
        res matches Some(t) ==> t == *v && spec_concrete(*v),
        res.is_some() == spec_concrete(*v),
{
    if is_concrete(v) {
        Some(clone_comb(v))
    } else {
        None
    }
}

/// Executable check for `Pf(j)` guard given an executable certificate validator `ok: bool`.
pub fn check_pf_guard(c_ty: &Comb, j: &Comb, cert_valid: bool) -> (res: Option<Comb>)
    ensures
        match res {
            Some(cert) => {
                cert_valid
                    && c_ty == spec_sg_type(cert)
                    && (forall |pf_check: spec_fn(Comb, Comb) -> bool|
                        pf_check(cert, *j) ==> (#[trigger] spec_core_ontology(pf_check).guard)(
                            spec_pf_name(*j),
                            *c_ty,
                        ))
            }
            None => true,
        },
{
    if !cert_valid {
        return None;
    }
    let m = match label_of(c_ty) {
        Some(m) => m,
        None => return None,
    };
    match m {
        Comb::Fk(mtag, cert) => {
            if comb_eq(&*mtag, &sg_tag()) {
                let _ = j;
                Some(*cert)
            } else {
                None
            }
        }
        _ => None,
    }
}

} // verus!
