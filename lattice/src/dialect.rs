use std::collections::HashMap;
use strata::hash::Digest32;
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{decode_ref44, encode_ref44, val_tag, Val64, ValTag, KIND_EXT};
use strata::wire::{WireBudget, WireError};

use crate::cap::CapPtr;
use crate::proof::{
    AxiomRule, ProofPool, ProofStep, RuleBook, DIALECT_ARITH, DIALECT_CAP, DIALECT_CORE,
    DIALECT_SSA, DIALECT_TREE, DIALECT_TRIAGE, OP_ARITH_ADD, OP_ARITH_EQ, OP_ARITH_LT,
    OP_ARITH_MUL, OP_ARITH_NEG, OP_ARITH_SUB, OP_CAP_ALLOC, OP_CAP_ATTEN, OP_CAP_FOT_DEREF,
    OP_CAP_LOAD, OP_CAP_PTR, OP_CAP_SCRUB, OP_CAP_STORE, OP_CORE_APP, OP_CORE_FST, OP_CORE_LAM,
    OP_CORE_LET, OP_CORE_PAIR, OP_CORE_SND, OP_SSA_ADD, OP_SSA_LET, OP_SSA_MUL, OP_SSA_NEG,
    OP_SSA_RET, OP_SSA_SUB, OP_TREE_APP, OP_TREE_LEAF, OP_TRIAGE_APP, OP_TRIAGE_LEAF,
};
use crate::term::{TermNode, TermPool, MAX_TERM_DEPTH};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum InternKey {
    ConstI64(i64),
    ConstSym(u32),
    BVar(u32),
    Meta(u32),
    Ref([u8; 32]),
    CycleRef(u32),
    Op {
        dialect: u32,
        op: u32,
        bind_mask: u32,
        children: Vec<u32>,
    },
}

/// Hash-consed ergonomic DAG builder over a verified `TermPool`.
pub struct TermBuilder {
    pub pool: TermPool,
    intern: HashMap<InternKey, u32>,
}

impl Default for TermBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl TermBuilder {
    pub fn from_pool(pool: TermPool) -> Self {
        Self {
            pool,
            intern: HashMap::new(),
        }
    }

    pub fn new() -> Self {
        Self {
            pool: TermPool::new(),
            intern: HashMap::new(),
        }
    }

    pub fn into_pool(self) -> TermPool {
        self.pool
    }

    fn intern_leaf(&mut self, key: InternKey, node: TermNode) -> u32 {
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let id = self.pool.push_leaf(node).expect("TermPool leaf capacity exceeded");
        self.intern.insert(key, id);
        id
    }

    pub fn i64(&mut self, val: i64) -> u32 {
        self.intern_leaf(InternKey::ConstI64(val), TermNode::ConstI64 { val })
    }

    pub fn sym(&mut self, sym: u32) -> u32 {
        self.intern_leaf(InternKey::ConstSym(sym), TermNode::ConstSym { sym })
    }

    pub fn bvar(&mut self, idx: u32) -> u32 {
        self.intern_leaf(InternKey::BVar(idx), TermNode::BVar { idx })
    }

    pub fn meta(&mut self, id: u32) -> u32 {
        self.intern_leaf(InternKey::Meta(id), TermNode::Meta { id })
    }

    /// Interns a content-addressed `TermNode::Ref` pointing to a 32-byte BLAKE3 digest.
    pub fn hash_ref(&mut self, hash: [u8; 32]) -> u32 {
        let key = InternKey::Ref(hash);
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let id = self.pool.push_ref(hash).expect("TermPool ref capacity exceeded");
        self.intern.insert(key, id);
        id
    }

    /// Interns a mutual-recursion cycle reference (`TermNode::CycleRef`) within an SCC.
    pub fn cycle_ref(&mut self, member_idx: u32) -> u32 {
        self.intern_leaf(InternKey::CycleRef(member_idx), TermNode::CycleRef { member_idx })
    }

    pub fn op(&mut self, dialect: u32, op: u32, bind_mask: u32, children: &[u32]) -> u32 {
        let key = InternKey::Op {
            dialect,
            op,
            bind_mask,
            children: children.to_vec(),
        };
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let id = self
            .pool
            .push_op(dialect, op, bind_mask, children)
            .expect("TermPool op capacity exceeded");
        self.intern.insert(key, id);
        id
    }

    // ---- Core Dialect Builders ----

    pub fn lam(&mut self, body: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_LAM, 1, &[body])
    }

    pub fn app(&mut self, fun: u32, arg: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_APP, 0, &[fun, arg])
    }

    pub fn let_in(&mut self, val: u32, body: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_LET, 2, &[val, body])
    }

    pub fn pair(&mut self, fst: u32, snd: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_PAIR, 0, &[fst, snd])
    }

    pub fn fst(&mut self, p: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_FST, 0, &[p])
    }

    pub fn snd(&mut self, p: u32) -> u32 {
        self.op(DIALECT_CORE, OP_CORE_SND, 0, &[p])
    }

    // ---- Arith Dialect Builders ----

    pub fn add(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_ADD, 0, &[a, b])
    }

    pub fn sub(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_SUB, 0, &[a, b])
    }

    pub fn mul(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_MUL, 0, &[a, b])
    }

    pub fn neg(&mut self, a: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_NEG, 0, &[a])
    }

    pub fn eq(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_EQ, 0, &[a, b])
    }

    pub fn lt(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_ARITH, OP_ARITH_LT, 0, &[a, b])
    }

    // ---- Tree Calculus (Δ) Dialect Builders ----

    pub fn delta(&mut self) -> u32 {
        self.op(DIALECT_TREE, OP_TREE_LEAF, 0, &[])
    }

    pub fn tapp(&mut self, f: u32, x: u32) -> u32 {
        self.op(DIALECT_TREE, OP_TREE_APP, 0, &[f, x])
    }

    /// Combinator K = Δ Δ
    pub fn tree_k(&mut self) -> u32 {
        let d = self.delta();
        self.tapp(d, d)
    }

    /// Combinator I = Δ (Δ Δ) (Δ Δ)
    pub fn tree_i(&mut self) -> u32 {
        let d = self.delta();
        let k = self.tapp(d, d);
        let dk = self.tapp(d, k);
        self.tapp(dk, k)
    }

    /// Composition B f g = (Δ (Δ g)) (K f) so ((B f g) y) ->* f (g y)
    pub fn tree_b_comp(&mut self, f: u32, g: u32) -> u32 {
        let d = self.delta();
        let dg = self.tapp(d, g);
        let ddg = self.tapp(d, dg);
        let k = self.tree_k();
        let kf = self.tapp(k, f);
        self.tapp(ddg, kf)
    }

    /// Combinator S = (Δ (Δ (K b))) d' in pure Tree Calculus Δ so (((S x) y) z) ->* (x z) (y z)
    pub fn tree_s(&mut self) -> u32 {
        let d = self.delta();
        let k = self.tree_k();
        let b = self.tree_b_comp(d, d);
        let d_prime = self.tree_b_comp(b, k);
        let kb = self.tapp(k, b);
        let dkb = self.tapp(d, kb);
        let ddkb = self.tapp(d, dkb);
        self.tapp(ddkb, d_prime)
    }

    // ---- 5-Rule Triage Calculus (`▽`) Builders ----

    pub fn nabla(&mut self) -> u32 {
        self.op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[])
    }

    pub fn napp(&mut self, fun: u32, arg: u32) -> u32 {
        self.op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[fun, arg])
    }

    /// 3-way structural match on `target`:
    /// `(((▽ ((▽ on_leaf) on_stem)) on_fork) target)`
    pub fn triage(&mut self, on_leaf: u32, on_stem: u32, on_fork: u32, target: u32) -> u32 {
        let d = self.nabla();
        let dw = self.napp(d, on_leaf);
        let dwx = self.napp(dw, on_stem);
        let d_dwx = self.napp(d, dwx);
        let d_dwx_y = self.napp(d_dwx, on_fork);
        self.napp(d_dwx_y, target)
    }

    /// Triage K = ▽ ▽
    pub fn triage_k(&mut self) -> u32 {
        let d = self.nabla();
        self.napp(d, d)
    }

    /// Triage I = (▽ (▽ K)) ▽
    /// Reduces: ((▽ (▽ K)) ▽) z -> (K z) (▽ z) -> z
    pub fn triage_i(&mut self) -> u32 {
        let d = self.nabla();
        let k = self.triage_k();
        let dk = self.napp(d, k);
        let ddk = self.napp(d, dk);
        self.napp(ddk, d)
    }

    /// Triage composition B f g = (▽ (▽ (K f))) g
    /// Reduces: (B f g) z -> ((K f) z) (g z) -> f (g z)
    pub fn triage_b_comp(&mut self, f: u32, g: u32) -> u32 {
        let d = self.nabla();
        let k = self.triage_k();
        let kf = self.napp(k, f);
        let dkf = self.napp(d, kf);
        let ddkf = self.napp(d, dkf);
        self.napp(ddkf, g)
    }

    /// Triage flip/right-const combinator C_const f g = (▽ (▽ f)) (K g)
    /// Reduces: (C_const f g) z -> (f z) ((K g) z) -> (f z) g
    pub fn triage_c_comp(&mut self, f: u32, g: u32) -> u32 {
        let d = self.nabla();
        let k = self.triage_k();
        let df = self.napp(d, f);
        let ddf = self.napp(d, df);
        let kg = self.napp(k, g);
        self.napp(ddf, kg)
    }

    /// Triage S combinator built strictly from `▽`: S = B ▽ ▽ = (▽ (▽ (K ▽))) ▽
    /// Reduces: S x -> ▽ (▽ x); S x y z -> (x z) (y z)
    pub fn triage_s(&mut self) -> u32 {
        let d = self.nabla();
        self.triage_b_comp(d, d)
    }

    /// Triage 1-step `fst` on `Fork(a, b) = (▽ a) b`:
    /// `(▽ (▽ ▽ ▽)) (▽ ▽)` — on Fork(u, v) reduces to `(K u) v -> u`.
    pub fn triage_fst_comb(&mut self) -> u32 {
        let d = self.nabla();
        let k = self.triage_k();
        let dw = self.napp(d, d);
        let dwx = self.napp(dw, d);
        let d_dwx = self.napp(d, dwx);
        self.napp(d_dwx, k)
    }

    /// Triage 1-step `snd` on `Fork(a, b) = (▽ a) b`:
    /// `(▽ (▽ ▽ ▽)) (K I)` — on Fork(u, v) reduces to `((K I) u) v -> I v -> v`.
    pub fn triage_snd_comb(&mut self) -> u32 {
        let d = self.nabla();
        let k = self.triage_k();
        let i = self.triage_i();
        let ki = self.napp(k, i);
        let dw = self.napp(d, d);
        let dwx = self.napp(dw, d);
        let d_dwx = self.napp(d, dwx);
        self.napp(d_dwx, ki)
    }

    // ---- SSA / Machine-IR Dialect Builders ----

    pub fn ssa_add(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_ADD, 0, &[a, b])
    }

    pub fn ssa_sub(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_SUB, 0, &[a, b])
    }

    pub fn ssa_mul(&mut self, a: u32, b: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_MUL, 0, &[a, b])
    }

    pub fn ssa_neg(&mut self, a: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_NEG, 0, &[a])
    }

    pub fn ssa_let(&mut self, rhs: u32, body: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_LET, 2, &[rhs, body])
    }

    pub fn ssa_ret(&mut self, v: u32) -> u32 {
        self.op(DIALECT_SSA, OP_SSA_RET, 0, &[v])
    }

    // ---- Twizzler Object-Relative Capability Dialect Builders ----

    pub fn cap_ptr(&mut self, obj_id: u32, offset: u32, span: u32, perms: u32, generation: u32) -> u32 {
        let a0 = self.i64(obj_id as i64);
        let a1 = self.i64(offset as i64);
        let a2 = self.i64(span as i64);
        let a3 = self.i64(perms as i64);
        let a4 = self.i64(generation as i64);
        self.op(DIALECT_CAP, OP_CAP_PTR, 0, &[a0, a1, a2, a3, a4])
    }

    pub fn cap_atten(&mut self, cap: u32, sub_off: u32, sub_span: u32, req_perms: u32) -> u32 {
        let a1 = self.i64(sub_off as i64);
        let a2 = self.i64(sub_span as i64);
        let a3 = self.i64(req_perms as i64);
        self.op(DIALECT_CAP, OP_CAP_ATTEN, 0, &[cap, a1, a2, a3])
    }

    pub fn cap_load(&mut self, mem: u32, cap: u32, idx: u32) -> u32 {
        let idx_t = self.i64(idx as i64);
        self.op(DIALECT_CAP, OP_CAP_LOAD, 0, &[mem, cap, idx_t])
    }

    pub fn cap_store(&mut self, mem: u32, cap: u32, idx: u32, val: u32) -> u32 {
        let idx_t = self.i64(idx as i64);
        self.op(DIALECT_CAP, OP_CAP_STORE, 0, &[mem, cap, idx_t, val])
    }

    pub fn cap_scrub(&mut self, mem: u32, cap: u32) -> u32 {
        self.op(DIALECT_CAP, OP_CAP_SCRUB, 0, &[mem, cap])
    }

    pub fn cap_alloc(&mut self, mem: u32, len: u32, init_val: u32) -> u32 {
        let len_t = self.i64(len as i64);
        self.op(DIALECT_CAP, OP_CAP_ALLOC, 0, &[mem, len_t, init_val])
    }

    pub fn cap_fot_deref(&mut self, mem: u32, src_cap: u32, slot: u32, req_perms: u32) -> u32 {
        let s_t = self.i64(slot as i64);
        let p_t = self.i64(req_perms as i64);
        self.op(DIALECT_CAP, OP_CAP_FOT_DEREF, 0, &[mem, src_cap, s_t, p_t])
    }
}

/// Ergonomic builder for `ProofPool`.
pub struct ProofBuilder {
    pub proofs: ProofPool,
}

impl Default for ProofBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ProofBuilder {
    pub fn new() -> Self {
        Self {
            proofs: ProofPool {
                steps: Vec::new(),
                sub_steps: Vec::new(),
                env_args: Vec::new(),
            },
        }
    }

    pub fn into_pool(self) -> ProofPool {
        self.proofs
    }

    fn push(&mut self, step: ProofStep) -> u32 {
        let id = self.proofs.steps.len() as u32;
        self.proofs.steps.push(step);
        id
    }

    pub fn refl(&mut self, term: u32) -> u32 {
        self.push(ProofStep::Refl { term })
    }

    pub fn symm(&mut self, sub: u32) -> u32 {
        self.push(ProofStep::Symm { sub })
    }

    pub fn trans(&mut self, left: u32, right: u32) -> u32 {
        self.push(ProofStep::Trans { left, right })
    }

    pub fn cong(
        &mut self,
        dialect: u32,
        op: u32,
        bind_mask: u32,
        sub_steps: &[u32],
        lhs_op: u32,
        rhs_op: u32,
    ) -> u32 {
        let steps_start = self.proofs.sub_steps.len() as u32;
        let steps_len = sub_steps.len() as u32;
        self.proofs.sub_steps.extend_from_slice(sub_steps);
        self.push(ProofStep::Cong {
            dialect,
            op,
            bind_mask,
            steps_start,
            steps_len,
            lhs_op,
            rhs_op,
        })
    }

    pub fn axiom_inst(
        &mut self,
        rule_id: u32,
        env: &[(u32, u32)],
        lhs_id: u32,
        rhs_id: u32,
    ) -> u32 {
        let env_start = self.proofs.env_args.len() as u32;
        let env_len = env.len() as u32;
        self.proofs.env_args.extend_from_slice(env);
        self.push(ProofStep::AxiomInst {
            rule_id,
            env_start,
            env_len,
            lhs_id,
            rhs_id,
        })
    }

    pub fn beta_reduce(&mut self, lam_app: u32, out_id: u32) -> u32 {
        self.push(ProofStep::BetaReduce { lam_app, out_id })
    }

    pub fn const_fold(&mut self, lhs_id: u32, rhs_id: u32) -> u32 {
        self.push(ProofStep::ConstFold { lhs_id, rhs_id })
    }

    pub fn tree_reduce(&mut self, lhs_id: u32, rhs_id: u32) -> u32 {
        self.push(ProofStep::TreeReduce { lhs_id, rhs_id })
    }

    pub fn cap_reduce(&mut self, lhs_id: u32, rhs_id: u32) -> u32 {
        self.push(ProofStep::CapReduce { lhs_id, rhs_id })
    }

    pub fn triage_reduce(&mut self, lhs_id: u32, rhs_id: u32) -> u32 {
        self.push(ProofStep::TriageReduce { lhs_id, rhs_id })
    }
}

/// Starter rule IDs for `build_starter_rulebook()`.
pub const RULE_ADD_COMM: u32 = 0;
pub const RULE_ADD_ZERO_R: u32 = 1;
pub const RULE_ADD_ASSOC: u32 = 2;
pub const RULE_MUL_COMM: u32 = 3;
pub const RULE_MUL_ZERO_R: u32 = 4;
pub const RULE_MUL_ONE_R: u32 = 5;
pub const RULE_SUB_SELF: u32 = 6;
pub const RULE_FST_PAIR: u32 = 7;
pub const RULE_SND_PAIR: u32 = 8;
pub const RULE_SSA_ADD: u32 = 9;
pub const RULE_SSA_SUB: u32 = 10;
pub const RULE_SSA_MUL: u32 = 11;
pub const RULE_SSA_NEG: u32 = 12;
pub const RULE_SSA_RET: u32 = 13;

/// Builds a starter equational `RuleBook` for `core` + `arith`.
pub fn build_starter_rulebook() -> RuleBook {
    let mut b = TermBuilder::new();
    let x = b.meta(0);
    let y = b.meta(1);
    let z = b.meta(2);
    let zero = b.i64(0);
    let one = b.i64(1);

    let mut rules = Vec::new();

    // 0: x + y = y + x
    let xy = b.add(x, y);
    let yx = b.add(y, x);
    rules.push(AxiomRule { lhs: xy, rhs: yx });

    // 1: x + 0 = x
    let x0 = b.add(x, zero);
    rules.push(AxiomRule { lhs: x0, rhs: x });

    // 2: (x + y) + z = x + (y + z)
    let x_y_z = b.add(xy, z);
    let yz = b.add(y, z);
    let x_yz = b.add(x, yz);
    rules.push(AxiomRule { lhs: x_y_z, rhs: x_yz });

    // 3: x * y = y * x
    let mxy = b.mul(x, y);
    let myx = b.mul(y, x);
    rules.push(AxiomRule { lhs: mxy, rhs: myx });

    // 4: x * 0 = 0
    let mx0 = b.mul(x, zero);
    rules.push(AxiomRule { lhs: mx0, rhs: zero });

    // 5: x * 1 = x
    let mx1 = b.mul(x, one);
    rules.push(AxiomRule { lhs: mx1, rhs: x });

    // 6: x - x = 0
    let sxx = b.sub(x, x);
    rules.push(AxiomRule { lhs: sxx, rhs: zero });

    // 7: fst(pair(x, y)) = x
    let pxy = b.pair(x, y);
    let fpxy = b.fst(pxy);
    rules.push(AxiomRule { lhs: fpxy, rhs: x });

    // 8: snd(pair(x, y)) = y
    let spxy = b.snd(pxy);
    rules.push(AxiomRule { lhs: spxy, rhs: y });

    // 9..13: SSA <-> Arith translation validation rules
    let sadd = b.ssa_add(x, y);
    rules.push(AxiomRule { lhs: sadd, rhs: xy });

    let ssub = b.ssa_sub(x, y);
    let asub = b.sub(x, y);
    rules.push(AxiomRule { lhs: ssub, rhs: asub });

    let smul = b.ssa_mul(x, y);
    let amul = b.mul(x, y);
    rules.push(AxiomRule { lhs: smul, rhs: amul });

    let sneg = b.ssa_neg(x);
    let aneg = b.neg(x);
    rules.push(AxiomRule { lhs: sneg, rhs: aneg });

    let sret = b.ssa_ret(x);
    rules.push(AxiomRule { lhs: sret, rhs: x });

    RuleBook {
        pats: b.into_pool(),
        rules,
    }
}

/// Evaluates constant arithmetic expressions in `pool` bottom-up, emitting a `ProofPool`
/// derivation `(id ≡ normalized_id)` verified by `verify_proof`.
pub fn eval_arith_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
) -> (u32, u32) {
    match pool.nodes[id as usize] {
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } if dialect == DIALECT_ARITH && bind_mask == 0 => {
            let children: Vec<u32> = (0..args_len)
                .map(|k| pool.args[(args_start as usize) + (k as usize)])
                .collect();
            let mut norm_children = Vec::with_capacity(children.len());
            let mut child_proofs = Vec::with_capacity(children.len());
            let mut any_changed = false;
            for &c in &children {
                let (nc, cp) = eval_arith_with_proof(pool, pb, c);
                if nc != c {
                    any_changed = true;
                }
                norm_children.push(nc);
                child_proofs.push(cp);
            }
            let cur_id = if any_changed {
                let new_op = pool
                    .push_op(dialect, op, bind_mask, &norm_children)
                    .expect("TermPool push_op failed");
                let cong_p = pb.cong(dialect, op, bind_mask, &child_proofs, id, new_op);
                (new_op, cong_p)
            } else {
                (id, pb.refl(id))
            };
            let (cur, cur_p) = cur_id;
            if op == OP_ARITH_NEG && norm_children.len() == 1 {
                if let TermNode::ConstI64 { val } = pool.nodes[norm_children[0] as usize] {
                    if let Some(neg) = val.checked_neg() {
                        let out = pool.push_leaf(TermNode::ConstI64 { val: neg }).unwrap();
                        let fp = pb.const_fold(cur, out);
                        return (out, pb.trans(cur_p, fp));
                    }
                }
            } else if norm_children.len() == 2 {
                if let (TermNode::ConstI64 { val: av }, TermNode::ConstI64 { val: bv }) = (
                    pool.nodes[norm_children[0] as usize],
                    pool.nodes[norm_children[1] as usize],
                ) {
                    let folded = match op {
                        OP_ARITH_ADD => av.checked_add(bv),
                        OP_ARITH_SUB => av.checked_sub(bv),
                        OP_ARITH_MUL => av.checked_mul(bv),
                        OP_ARITH_EQ => Some(if av == bv { 1 } else { 0 }),
                        OP_ARITH_LT => Some(if av < bv { 1 } else { 0 }),
                        _ => None,
                    };
                    if let Some(v) = folded {
                        let out = pool.push_leaf(TermNode::ConstI64 { val: v }).unwrap();
                        let fp = pb.const_fold(cur, out);
                        return (out, pb.trans(cur_p, fp));
                    }
                }
            }
            (cur, cur_p)
        }
        _ => (id, pb.refl(id)),
    }
}

/// Performs one head β-reduction step if `id` is `(λ body) arg`, emitting a `BetaReduce` proof step.
pub fn beta_step_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
) -> Option<(u32, u32)> {
    let TermNode::Op {
        dialect: DIALECT_CORE,
        op: OP_CORE_APP,
        bind_mask: 0,
        args_start,
        args_len: 2,
    } = pool.nodes[id as usize]
    else {
        return None;
    };
    let lam_id = pool.args[args_start as usize];
    let arg_id = pool.args[args_start as usize + 1];
    let TermNode::Op {
        dialect: DIALECT_CORE,
        op: OP_CORE_LAM,
        bind_mask: 1,
        args_start: ls,
        args_len: 1,
    } = pool.nodes[lam_id as usize]
    else {
        return None;
    };
    let body_id = pool.args[ls as usize];
    let out_id = pool.subst_bvar(body_id, arg_id, 0, 0)?;
    let p = pb.beta_reduce(id, out_id);
    Some((out_id, p))
}

/// Performs a single leftmost-outermost (normal-order) Tree Calculus (`Δ`) reduction step,
/// emitting a verified `Cong` + `TreeReduce` proof witness `(id ≡ out_id)`.
pub fn tree_step_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
) -> Option<(u32, u32)> {
    let TermNode::Op {
        dialect: DIALECT_TREE,
        op: OP_TREE_APP,
        bind_mask: 0,
        args_start,
        args_len: 2,
    } = pool.nodes[id as usize]
    else {
        return None;
    };
    let f2 = pool.args[args_start as usize];
    let z = pool.args[args_start as usize + 1];

    // Check head redex: ((Δ @ a) @ y) @ z
    if let TermNode::Op {
        dialect: DIALECT_TREE,
        op: OP_TREE_APP,
        bind_mask: 0,
        args_start: s2,
        args_len: 2,
    } = pool.nodes[f2 as usize]
    {
        let f1 = pool.args[s2 as usize];
        let y = pool.args[s2 as usize + 1];
        if let TermNode::Op {
            dialect: DIALECT_TREE,
            op: OP_TREE_APP,
            bind_mask: 0,
            args_start: s1,
            args_len: 2,
        } = pool.nodes[f1 as usize]
        {
            let leaf = pool.args[s1 as usize];
            let a = pool.args[s1 as usize + 1];
            if matches!(
                pool.nodes[leaf as usize],
                TermNode::Op {
                    dialect: DIALECT_TREE,
                    op: OP_TREE_LEAF,
                    bind_mask: 0,
                    args_len: 0,
                    ..
                }
            ) {
                // Rule 1: Δ Δ y z -> y
                if matches!(
                    pool.nodes[a as usize],
                    TermNode::Op {
                        dialect: DIALECT_TREE,
                        op: OP_TREE_LEAF,
                        bind_mask: 0,
                        args_len: 0,
                        ..
                    }
                ) {
                    let p = pb.tree_reduce(id, y);
                    return Some((y, p));
                }
                if let TermNode::Op {
                    dialect: DIALECT_TREE,
                    op: OP_TREE_APP,
                    bind_mask: 0,
                    args_start: sa,
                    args_len: 2,
                } = pool.nodes[a as usize]
                {
                    let a_left = pool.args[sa as usize];
                    let x = pool.args[sa as usize + 1];
                    // Rule 2: Δ (Δ x) y z -> (y z) (x z)
                    if matches!(
                        pool.nodes[a_left as usize],
                        TermNode::Op {
                            dialect: DIALECT_TREE,
                            op: OP_TREE_LEAF,
                            bind_mask: 0,
                            args_len: 0,
                            ..
                        }
                    ) {
                        let yz = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[y, z])?;
                        let xz = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[x, z])?;
                        let out = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[yz, xz])?;
                        let p = pb.tree_reduce(id, out);
                        return Some((out, p));
                    }
                    // Rule 3: Δ (Δ w x) y z -> (z w) x
                    if let TermNode::Op {
                        dialect: DIALECT_TREE,
                        op: OP_TREE_APP,
                        bind_mask: 0,
                        args_start: sal,
                        args_len: 2,
                    } = pool.nodes[a_left as usize]
                    {
                        let a_leaf = pool.args[sal as usize];
                        let w = pool.args[sal as usize + 1];
                        if matches!(
                            pool.nodes[a_leaf as usize],
                            TermNode::Op {
                                dialect: DIALECT_TREE,
                                op: OP_TREE_LEAF,
                                bind_mask: 0,
                                args_len: 0,
                                ..
                            }
                        ) {
                            let zw = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[z, w])?;
                            let out = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[zw, x])?;
                            let p = pb.tree_reduce(id, out);
                            return Some((out, p));
                        }
                    }
                }
            }
        }
    }

    // Normal-order congruence: try left child first, then right child.
    if let Some((nf2, pf2)) = tree_step_with_proof(pool, pb, f2) {
        let pz = pb.refl(z);
        let out = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[nf2, z])?;
        let cong = pb.cong(DIALECT_TREE, OP_TREE_APP, 0, &[pf2, pz], id, out);
        return Some((out, cong));
    }
    if let Some((nz, pz)) = tree_step_with_proof(pool, pb, z) {
        let pf2 = pb.refl(f2);
        let out = pool.push_op(DIALECT_TREE, OP_TREE_APP, 0, &[f2, nz])?;
        let cong = pb.cong(DIALECT_TREE, OP_TREE_APP, 0, &[pf2, pz], id, out);
        return Some((out, cong));
    }
    None
}

/// Reduces a Tree Calculus (`Δ`) term up to `fuel` steps, returning `(normal_id, proof_step_id)`.
pub fn tree_eval_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
    fuel: usize,
) -> (u32, u32) {
    let mut cur = id;
    let mut proof = pb.refl(id);
    for _ in 0..fuel {
        let Some((next, step_p)) = tree_step_with_proof(pool, pb, cur) else {
            break;
        };
        cur = next;
        proof = pb.trans(proof, step_p);
    }
    (cur, proof)
}

/// One step of 5-rule Triage Calculus (`▽`) reduction with DAG memoization over `TermPool` IDs.
pub fn triage_step_with_proof_memo(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
    memo: &mut std::collections::HashMap<u32, Option<(u32, u32)>>,
) -> Option<(u32, u32)> {
    if let Some(&cached) = memo.get(&id) {
        return cached;
    }
    let res = triage_step_with_proof_inner(pool, pb, id, memo);
    memo.insert(id, res);
    res
}

/// One step of 5-rule Triage Calculus (`▽`) reduction with a `ProofStep::TriageReduce` witness.
pub fn triage_step_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
) -> Option<(u32, u32)> {
    let mut memo = std::collections::HashMap::new();
    triage_step_with_proof_memo(pool, pb, id, &mut memo)
}

fn triage_step_with_proof_inner(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
    memo: &mut std::collections::HashMap<u32, Option<(u32, u32)>>,
) -> Option<(u32, u32)> {
    let TermNode::Op {
        dialect: DIALECT_TRIAGE,
        op: OP_TRIAGE_APP,
        bind_mask: 0,
        args_start: s2,
        args_len: 2,
    } = pool.nodes[id as usize]
    else {
        return None;
    };
    let f2 = pool.args[s2 as usize];
    let z = pool.args[s2 as usize + 1];

    if let TermNode::Op {
        dialect: DIALECT_TRIAGE,
        op: OP_TRIAGE_APP,
        bind_mask: 0,
        args_start: s1,
        args_len: 2,
    } = pool.nodes[f2 as usize]
    {
        let f1 = pool.args[s1 as usize];
        let y = pool.args[s1 as usize + 1];
        if let TermNode::Op {
            dialect: DIALECT_TRIAGE,
            op: OP_TRIAGE_APP,
            bind_mask: 0,
            args_start: s0,
            args_len: 2,
        } = pool.nodes[f1 as usize]
        {
            let leaf = pool.args[s0 as usize];
            let a = pool.args[s0 as usize + 1];
            if matches!(
                pool.nodes[leaf as usize],
                TermNode::Op {
                    dialect: DIALECT_TRIAGE,
                    op: OP_TRIAGE_LEAF,
                    bind_mask: 0,
                    args_len: 0,
                    ..
                }
            ) {
                // Rule 1: ▽ ▽ y z -> y
                if matches!(
                    pool.nodes[a as usize],
                    TermNode::Op {
                        dialect: DIALECT_TRIAGE,
                        op: OP_TRIAGE_LEAF,
                        bind_mask: 0,
                        args_len: 0,
                        ..
                    }
                ) {
                    let p = pb.triage_reduce(id, y);
                    return Some((y, p));
                }
                if let TermNode::Op {
                    dialect: DIALECT_TRIAGE,
                    op: OP_TRIAGE_APP,
                    bind_mask: 0,
                    args_start: sa,
                    args_len: 2,
                } = pool.nodes[a as usize]
                {
                    let a_left = pool.args[sa as usize];
                    let x = pool.args[sa as usize + 1];
                    // Rule 2: ▽ (▽ x) y z -> (x z) (y z)
                    if matches!(
                        pool.nodes[a_left as usize],
                        TermNode::Op {
                            dialect: DIALECT_TRIAGE,
                            op: OP_TRIAGE_LEAF,
                            bind_mask: 0,
                            args_len: 0,
                            ..
                        }
                    ) {
                        let xz = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[x, z])?;
                        let yz = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[y, z])?;
                        let out = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[xz, yz])?;
                        let p = pb.triage_reduce(id, out);
                        return Some((out, p));
                    }
                    // Rules 3a-3c: ▽ (▽ w x) y z
                    if let TermNode::Op {
                        dialect: DIALECT_TRIAGE,
                        op: OP_TRIAGE_APP,
                        bind_mask: 0,
                        args_start: sal,
                        args_len: 2,
                    } = pool.nodes[a_left as usize]
                    {
                        let a_leaf = pool.args[sal as usize];
                        let w = pool.args[sal as usize + 1];
                        if matches!(
                            pool.nodes[a_leaf as usize],
                            TermNode::Op {
                                dialect: DIALECT_TRIAGE,
                                op: OP_TRIAGE_LEAF,
                                bind_mask: 0,
                                args_len: 0,
                                ..
                            }
                        ) {
                            // Rule 3a: z = ▽ -> w
                            if matches!(
                                pool.nodes[z as usize],
                                TermNode::Op {
                                    dialect: DIALECT_TRIAGE,
                                    op: OP_TRIAGE_LEAF,
                                    bind_mask: 0,
                                    args_len: 0,
                                    ..
                                }
                            ) {
                                let p = pb.triage_reduce(id, w);
                                return Some((w, p));
                            }
                            if let TermNode::Op {
                                dialect: DIALECT_TRIAGE,
                                op: OP_TRIAGE_APP,
                                bind_mask: 0,
                                args_start: sz,
                                args_len: 2,
                            } = pool.nodes[z as usize]
                            {
                                let z_left = pool.args[sz as usize];
                                let z_arg = pool.args[sz as usize + 1];
                                // Rule 3b: z = (▽ u) -> x u
                                if matches!(
                                    pool.nodes[z_left as usize],
                                    TermNode::Op {
                                        dialect: DIALECT_TRIAGE,
                                        op: OP_TRIAGE_LEAF,
                                        bind_mask: 0,
                                        args_len: 0,
                                        ..
                                    }
                                ) {
                                    let out = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[x, z_arg])?;
                                    let p = pb.triage_reduce(id, out);
                                    return Some((out, p));
                                }
                                // Rule 3c: z = ((▽ u) v) -> (y u) v
                                if let TermNode::Op {
                                    dialect: DIALECT_TRIAGE,
                                    op: OP_TRIAGE_APP,
                                    bind_mask: 0,
                                    args_start: szl,
                                    args_len: 2,
                                } = pool.nodes[z_left as usize]
                                {
                                    let z_leaf = pool.args[szl as usize];
                                    let u = pool.args[szl as usize + 1];
                                    if matches!(
                                        pool.nodes[z_leaf as usize],
                                        TermNode::Op {
                                            dialect: DIALECT_TRIAGE,
                                            op: OP_TRIAGE_LEAF,
                                            bind_mask: 0,
                                            args_len: 0,
                                            ..
                                        }
                                    ) {
                                        let yu = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[y, u])?;
                                        let out = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[yu, z_arg])?;
                                        let p = pb.triage_reduce(id, out);
                                        return Some((out, p));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Normal-order congruence: reduce left child first, then argument (needed for 3a-3c dispatch).
    if let Some((nf2, pf2)) = triage_step_with_proof_memo(pool, pb, f2, memo) {
        let pz = pb.refl(z);
        let out = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[nf2, z])?;
        let cong = pb.cong(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[pf2, pz], id, out);
        return Some((out, cong));
    }
    if let Some((nz, pz)) = triage_step_with_proof_memo(pool, pb, z, memo) {
        let pf2 = pb.refl(f2);
        let out = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[f2, nz])?;
        let cong = pb.cong(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[pf2, pz], id, out);
        return Some((out, cong));
    }
    None
}

/// Reduces a 5-rule Triage Calculus (`▽`) term up to `fuel` steps using DAG memoization,
/// returning `(normal_id, proof_step_id)`.
pub fn triage_eval_with_proof(
    pool: &mut TermPool,
    pb: &mut ProofBuilder,
    id: u32,
    fuel: usize,
) -> (u32, u32) {
    let mut cur = id;
    let mut proof = pb.refl(id);
    let mut memo = std::collections::HashMap::new();
    for _ in 0..fuel {
        let Some((next, step_p)) = triage_step_with_proof_memo(pool, pb, cur, &mut memo) else {
            break;
        };
        cur = next;
        proof = pb.trans(proof, step_p);
    }
    (cur, proof)
}

// ============================================================================
// Canonical `strata` Val64 Serialization, BLAKE3 Merkle Hashing & STRATA01 Wire
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrataCodecError {
    TermOutOfBounds,
    DepthExceeded,
    StrataAllocFailed,
    Wire(WireError),
    MalformedRecord,
}

impl From<WireError> for StrataCodecError {
    fn from(e: WireError) -> Self {
        StrataCodecError::Wire(e)
    }
}

pub fn encode_term_strata(
    pool: &TermPool,
    id: u32,
    store: &mut StrataStore,
) -> Result<StrataRef, StrataCodecError> {
    if (id as usize) >= pool.nodes.len() {
        return Err(StrataCodecError::TermOutOfBounds);
    }
    let mut memo: Vec<Option<StrataRef>> = vec![None; (id as usize) + 1];
    encode_term_rec(pool, id, store, &mut memo, 0)
}

fn encode_term_rec(
    pool: &TermPool,
    id: u32,
    store: &mut StrataStore,
    memo: &mut [Option<StrataRef>],
    depth: usize,
) -> Result<StrataRef, StrataCodecError> {
    if depth > MAX_TERM_DEPTH {
        return Err(StrataCodecError::DepthExceeded);
    }
    if let Some(r) = memo[id as usize] {
        return Ok(r);
    }
    let sr = match pool.nodes[id as usize] {
        TermNode::ConstI64 { val } => {
            let k = store.int(0).ok_or(StrataCodecError::StrataAllocFailed)?;
            let v = store.int(val).ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"v", v)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::ConstSym { sym } => {
            let k = store.int(1).ok_or(StrataCodecError::StrataAllocFailed)?;
            let v = store
                .int(sym as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"v", v)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::BVar { idx } => {
            let k = store.int(2).ok_or(StrataCodecError::StrataAllocFailed)?;
            let v = store
                .int(idx as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"v", v)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::Meta { id: mid } => {
            let k = store.int(3).ok_or(StrataCodecError::StrataAllocFailed)?;
            let v = store
                .int(mid as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"v", v)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::Ref { hash_idx } => {
            let h_bytes = pool
                .hashes
                .get(hash_idx as usize)
                .ok_or(StrataCodecError::MalformedRecord)?;
            let k = store.int(5).ok_or(StrataCodecError::StrataAllocFailed)?;
            let h = store.bin(h_bytes).ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"h", h)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::CycleRef { member_idx } => {
            let k = store.int(6).ok_or(StrataCodecError::StrataAllocFailed)?;
            let v = store
                .int(member_idx as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"v", v)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
        TermNode::Op {
            dialect,
            op,
            bind_mask,
            args_start,
            args_len,
        } => {
            let mut child_refs = Vec::with_capacity(args_len as usize);
            for i in 0..(args_len as usize) {
                let cid = pool.args[(args_start as usize) + i];
                child_refs.push(encode_term_rec(pool, cid, store, memo, depth + 1)?);
            }
            let k = store.int(4).ok_or(StrataCodecError::StrataAllocFailed)?;
            let d = store
                .int(dialect as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            let o = store
                .int(op as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            let b = store
                .int(bind_mask as i64)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            let args = store
                .vec_from_slice(&child_refs)
                .ok_or(StrataCodecError::StrataAllocFailed)?;
            store
                .record_new(&[(b"k", k), (b"d", d), (b"o", o), (b"b", b), (b"a", args)])
                .ok_or(StrataCodecError::StrataAllocFailed)?
        }
    };
    memo[id as usize] = Some(sr);
    Ok(sr)
}

pub fn decode_term_strata(
    store: &StrataStore,
    root: StrataRef,
    out_pool: &mut TermPool,
) -> Result<u32, StrataCodecError> {
    decode_term_rec(store, root, out_pool, 0)
}

fn decode_term_rec(
    store: &StrataStore,
    r: StrataRef,
    out_pool: &mut TermPool,
    depth: usize,
) -> Result<u32, StrataCodecError> {
    if depth > MAX_TERM_DEPTH {
        return Err(StrataCodecError::DepthExceeded);
    }
    let k_ref = store
        .record_get(r, b"k")
        .ok_or(StrataCodecError::MalformedRecord)?;
    let kind = store
        .read_i64(k_ref)
        .ok_or(StrataCodecError::MalformedRecord)?;
    match kind {
        0 => {
            let v = store
                .read_i64(
                    store
                        .record_get(r, b"v")
                        .ok_or(StrataCodecError::MalformedRecord)?,
                )
                .ok_or(StrataCodecError::MalformedRecord)?;
            out_pool
                .push_leaf(TermNode::ConstI64 { val: v })
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        1 => {
            let v = store
                .read_i64(
                    store
                        .record_get(r, b"v")
                        .ok_or(StrataCodecError::MalformedRecord)?,
                )
                .ok_or(StrataCodecError::MalformedRecord)?;
            let sym = u32::try_from(v).map_err(|_| StrataCodecError::MalformedRecord)?;
            out_pool
                .push_leaf(TermNode::ConstSym { sym })
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        2 => {
            let v = store
                .read_i64(
                    store
                        .record_get(r, b"v")
                        .ok_or(StrataCodecError::MalformedRecord)?,
                )
                .ok_or(StrataCodecError::MalformedRecord)?;
            let idx = u32::try_from(v).map_err(|_| StrataCodecError::MalformedRecord)?;
            out_pool
                .push_leaf(TermNode::BVar { idx })
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        3 => {
            let v = store
                .read_i64(
                    store
                        .record_get(r, b"v")
                        .ok_or(StrataCodecError::MalformedRecord)?,
                )
                .ok_or(StrataCodecError::MalformedRecord)?;
            let mid = u32::try_from(v).map_err(|_| StrataCodecError::MalformedRecord)?;
            out_pool
                .push_leaf(TermNode::Meta { id: mid })
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        4 => {
            let d = u32::try_from(
                store
                    .read_i64(
                        store
                            .record_get(r, b"d")
                            .ok_or(StrataCodecError::MalformedRecord)?,
                    )
                    .ok_or(StrataCodecError::MalformedRecord)?,
            )
            .map_err(|_| StrataCodecError::MalformedRecord)?;
            let o = u32::try_from(
                store
                    .read_i64(
                        store
                            .record_get(r, b"o")
                            .ok_or(StrataCodecError::MalformedRecord)?,
                    )
                    .ok_or(StrataCodecError::MalformedRecord)?,
            )
            .map_err(|_| StrataCodecError::MalformedRecord)?;
            let b = u32::try_from(
                store
                    .read_i64(
                        store
                            .record_get(r, b"b")
                            .ok_or(StrataCodecError::MalformedRecord)?,
                    )
                    .ok_or(StrataCodecError::MalformedRecord)?,
            )
            .map_err(|_| StrataCodecError::MalformedRecord)?;
            let args_ref = store
                .record_get(r, b"a")
                .ok_or(StrataCodecError::MalformedRecord)?;
            let n = store
                .vec_len(args_ref)
                .ok_or(StrataCodecError::MalformedRecord)?;
            if n > 32 {
                return Err(StrataCodecError::MalformedRecord);
            }
            let mut children = Vec::with_capacity(n as usize);
            for i in 0..n {
                let c_ref = store
                    .vec_get(args_ref, i)
                    .ok_or(StrataCodecError::MalformedRecord)?;
                children.push(decode_term_rec(store, c_ref, out_pool, depth + 1)?);
            }
            out_pool
                .push_op(d, o, b, &children)
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        5 => {
            let h_ref = store
                .record_get(r, b"h")
                .ok_or(StrataCodecError::MalformedRecord)?;
            let bytes = store
                .read_bytes(h_ref)
                .ok_or(StrataCodecError::MalformedRecord)?;
            if bytes.len() != 32 {
                return Err(StrataCodecError::MalformedRecord);
            }
            let mut hash = [0u8; 32];
            hash.copy_from_slice(&bytes);
            out_pool
                .push_ref(hash)
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        6 => {
            let v = store
                .read_i64(
                    store
                        .record_get(r, b"v")
                        .ok_or(StrataCodecError::MalformedRecord)?,
                )
                .ok_or(StrataCodecError::MalformedRecord)?;
            let member_idx = u32::try_from(v).map_err(|_| StrataCodecError::MalformedRecord)?;
            out_pool
                .push_leaf(TermNode::CycleRef { member_idx })
                .ok_or(StrataCodecError::StrataAllocFailed)
        }
        _ => Err(StrataCodecError::MalformedRecord),
    }
}

/// Collects all unique 32-byte content digests referenced via `TermNode::Ref`
/// anywhere within the DAG rooted at `pool[id]`, returned in canonical sorted order.
pub fn collect_term_refs(pool: &TermPool, id: u32) -> Vec<[u8; 32]> {
    let mut visited = std::collections::HashSet::new();
    let mut refs = std::collections::BTreeSet::new();
    let mut stack = vec![id];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        if let Some(&node) = pool.nodes.get(cur as usize) {
            match node {
                TermNode::Ref { hash_idx } => {
                    if let Some(&h) = pool.hashes.get(hash_idx as usize) {
                        refs.insert(h);
                    }
                }
                TermNode::Op {
                    args_start,
                    args_len,
                    ..
                } => {
                    for k in 0..(args_len as usize) {
                        if let Some(&cid) = pool.args.get((args_start as usize) + k) {
                            stack.push(cid);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    refs.into_iter().collect()
}

/// Copies `pool[id]` into `out_pool`, replacing any `TermNode::Ref(old_hash)` present
/// in `rewrites` with `TermNode::Ref(new_hash)`. Returns `(new_root_id, changed)`.
pub fn rewrite_term_refs(
    pool: &TermPool,
    id: u32,
    rewrites: &std::collections::BTreeMap<[u8; 32], [u8; 32]>,
    out_pool: &mut TermPool,
) -> (u32, bool) {
    fn rec(
        pool: &TermPool,
        id: u32,
        rewrites: &std::collections::BTreeMap<[u8; 32], [u8; 32]>,
        out_pool: &mut TermPool,
        memo: &mut HashMap<u32, (u32, bool)>,
    ) -> (u32, bool) {
        if let Some(&res) = memo.get(&id) {
            return res;
        }
        let res = match pool.nodes[id as usize] {
            TermNode::ConstI64 { val } => (out_pool.push_leaf(TermNode::ConstI64 { val }).unwrap(), false),
            TermNode::ConstSym { sym } => (out_pool.push_leaf(TermNode::ConstSym { sym }).unwrap(), false),
            TermNode::BVar { idx } => (out_pool.push_leaf(TermNode::BVar { idx }).unwrap(), false),
            TermNode::Meta { id: mid } => (out_pool.push_leaf(TermNode::Meta { id: mid }).unwrap(), false),
            TermNode::CycleRef { member_idx } => (
                out_pool.push_leaf(TermNode::CycleRef { member_idx }).unwrap(),
                false,
            ),
            TermNode::Ref { hash_idx } => {
                let h = pool.hashes[hash_idx as usize];
                if let Some(&new_h) = rewrites.get(&h) {
                    (out_pool.push_ref(new_h).unwrap(), new_h != h)
                } else {
                    (out_pool.push_ref(h).unwrap(), false)
                }
            }
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let mut children = Vec::with_capacity(args_len as usize);
                let mut changed = false;
                for k in 0..(args_len as usize) {
                    let cid = pool.args[(args_start as usize) + k];
                    let (new_cid, c_changed) = rec(pool, cid, rewrites, out_pool, memo);
                    children.push(new_cid);
                    changed |= c_changed;
                }
                (
                    out_pool.push_op(dialect, op, bind_mask, &children).unwrap(),
                    changed,
                )
            }
        };
        memo.insert(id, res);
        res
    }
    let mut memo = HashMap::new();
    rec(pool, id, rewrites, out_pool, &mut memo)
}

/// Unison-style canonical Strongly Connected Component (SCC) hashing for mutually recursive
/// definitions whose internal self-calls are encoded as `TermNode::CycleRef { member_idx }`.
///
/// Computes:
/// - `scc_hash`: canonical STRATA BLAKE3 Merkle hash of the ordered SCC member tuple.
/// - `member_hashes[i]`: canonical STRATA BLAKE3 Merkle hash of `{ scc: scc_hash, i }` for each
///   member `i in 0..member_ids.len()`.
pub fn hash_scc_component(
    pool: &TermPool,
    member_ids: &[u32],
) -> Result<(Digest32, Vec<Digest32>), StrataCodecError> {
    if member_ids.is_empty() {
        return Err(StrataCodecError::MalformedRecord);
    }
    let mut store = StrataStore::new();
    let mut encoded = Vec::with_capacity(member_ids.len());
    for &mid in member_ids {
        encoded.push(encode_term_strata(pool, mid, &mut store)?);
    }
    let vec_ref = store
        .vec_from_slice(&encoded)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let scc_tag = store.int(7).ok_or(StrataCodecError::StrataAllocFailed)?;
    let scc_rec = store
        .record_new(&[(b"k", scc_tag), (b"m", vec_ref)])
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let scc_hash = store
        .merkle_hash(scc_rec)
        .ok_or(StrataCodecError::StrataAllocFailed)?;

    let mut member_hashes = Vec::with_capacity(member_ids.len());
    for i in 0..member_ids.len() {
        let mut mstore = StrataStore::new();
        let h_ref = mstore
            .bin(&scc_hash)
            .ok_or(StrataCodecError::StrataAllocFailed)?;
        let idx_ref = mstore
            .int(i as i64)
            .ok_or(StrataCodecError::StrataAllocFailed)?;
        let m_rec = mstore
            .record_new(&[(b"scc", h_ref), (b"i", idx_ref)])
            .ok_or(StrataCodecError::StrataAllocFailed)?;
        let mh = mstore
            .merkle_hash(m_rec)
            .ok_or(StrataCodecError::StrataAllocFailed)?;
        member_hashes.push(mh);
    }
    Ok((scc_hash, member_hashes))
}

pub fn hash_term_blake3(pool: &TermPool, id: u32) -> Result<Digest32, StrataCodecError> {
    let mut store = StrataStore::new();
    let root = encode_term_strata(pool, id, &mut store)?;
    store
        .merkle_hash(root)
        .ok_or(StrataCodecError::StrataAllocFailed)
}

pub fn export_term_wire(pool: &TermPool, id: u32) -> Result<(Digest32, Vec<u8>), StrataCodecError> {
    let mut store = StrataStore::new();
    let root = encode_term_strata(pool, id, &mut store)?;
    let hash = store
        .merkle_hash(root)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let bytes = store
        .export_wire(root)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    Ok((hash, bytes))
}

pub fn import_term_wire(
    bytes: &[u8],
    out_pool: &mut TermPool,
) -> Result<(Digest32, u32), StrataCodecError> {
    import_term_wire_bounded(bytes, out_pool, 1_000_000, 4_000_000)
}

pub fn import_term_wire_bounded(
    bytes: &[u8],
    out_pool: &mut TermPool,
    max_expanded_nodes: u32,
    max_arena_words: u32,
) -> Result<(Digest32, u32), StrataCodecError> {
    let budget = WireBudget {
        max_expanded_nodes: max_expanded_nodes as u64,
        max_depth: (MAX_TERM_DEPTH + 16) as u32,
        max_arena_words: max_arena_words as usize,
    };
    let (store, root, digest, _stats) = StrataStore::import_wire(bytes, budget)?;
    let id = decode_term_strata(&store, root, out_pool)?;
    Ok((digest, id))
}

/// Encodes a capability's intra-object relative word offset into a canonical `strata` `Ref44` `Val64`.
pub fn cap_offset_to_val64_ref44(cap: CapPtr) -> Val64 {
    encode_ref44(KIND_EXT, cap.offset as i64)
}

/// Decodes an intra-object capability word offset from a `strata` `Ref44` `Val64`.
pub fn val64_ref44_to_offset(val: Val64) -> Option<u32> {
    if !matches!(val_tag(val), ValTag::Ref44) {
        return None;
    }
    let (kind, rel) = decode_ref44(val);
    if kind == KIND_EXT && rel >= 0 && rel <= u32::MAX as i64 {
        Some(rel as u32)
    } else {
        None
    }
}

/// Serializes a `CapPtr` (plus optional Twizzler FOT `Digest32`) into a `strata` `StrataStore` record.
pub fn encode_cap_strata(
    store: &mut StrataStore,
    cap: CapPtr,
    fot_digest: Option<Digest32>,
) -> Result<StrataRef, StrataCodecError> {
    let obj_r = store
        .int(cap.obj_id as i64)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let off_r = store
        .int(cap.offset as i64)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let sp_r = store
        .int(cap.span as i64)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let p_r = store
        .int(cap.perms as i64)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let g_r = store
        .int(cap.generation as i64)
        .ok_or(StrataCodecError::StrataAllocFailed)?;
    let d_r = match fot_digest {
        Some(d) => store
            .bin(&d)
            .ok_or(StrataCodecError::StrataAllocFailed)?,
        None => StrataStore::nil(),
    };
    store
        .record_new(&[
            (b"obj", obj_r),
            (b"off", off_r),
            (b"span", sp_r),
            (b"perms", p_r),
            (b"gen", g_r),
            (b"fot", d_r),
        ])
        .ok_or(StrataCodecError::StrataAllocFailed)
}

pub fn decode_cap_strata(
    store: &StrataStore,
    r: StrataRef,
) -> Result<(CapPtr, Option<Digest32>), StrataCodecError> {
    let get_u32 = |field: &[u8]| -> Result<u32, StrataCodecError> {
        let fr = store
            .record_get(r, field)
            .ok_or(StrataCodecError::MalformedRecord)?;
        let v = store.read_i64(fr).ok_or(StrataCodecError::MalformedRecord)?;
        u32::try_from(v).map_err(|_| StrataCodecError::MalformedRecord)
    };
    let cap = CapPtr {
        obj_id: get_u32(b"obj")?,
        offset: get_u32(b"off")?,
        span: get_u32(b"span")?,
        perms: get_u32(b"perms")?,
        generation: get_u32(b"gen")?,
    };
    let fot_r = store
        .record_get(r, b"fot")
        .ok_or(StrataCodecError::MalformedRecord)?;
    let fot_digest = if let Some(bytes) = store.read_bytes(fot_r) {
        if bytes.len() != 32 {
            return Err(StrataCodecError::MalformedRecord);
        }
        let mut arr = [0u8; 32];
        arr.copy_from_slice(&bytes);
        Some(arr)
    } else {
        None
    };
    Ok((cap, fot_digest))
}

// ============================================================================
// L4c: Comb <-> TermPool Bridge, VerifiedRuleBook & Pf[J] Native Jet
// ============================================================================

/// Encodes a big-step CBV `Comb` value into a `DIALECT_TRIAGE` term in `TermPool`:
/// - `Lf` -> `▽`
/// - `Sm(x)` -> `(▽ x)`
/// - `Fk(a, b)` -> `((▽ a) b)`
pub fn comb_to_triage_term(pool: &mut TermPool, c: &crate::tree_core::Comb) -> Option<u32> {
    use crate::tree_core::Comb;
    match c {
        Comb::Lf => pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[]),
        Comb::Sm(x) => {
            let d = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[])?;
            let xt = comb_to_triage_term(pool, x)?;
            pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[d, xt])
        }
        Comb::Fk(a, b) => {
            let d = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_LEAF, 0, &[])?;
            let at = comb_to_triage_term(pool, a)?;
            let da = pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[d, at])?;
            let bt = comb_to_triage_term(pool, b)?;
            pool.push_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[da, bt])
        }
    }
}

/// Decodes a normal-form `DIALECT_TRIAGE` value (`▽`, `▽ x`, `(▽ a) b`) into a `Comb`.
/// Returns `None` if the term contains non-triage nodes or reducible 3-arg applications.
pub fn triage_term_to_comb(pool: &TermPool, id: u32) -> Option<crate::tree_core::Comb> {
    use crate::tree_core::Comb;
    let node = pool.nodes.get(id as usize)?;
    match *node {
        TermNode::Op {
            dialect: DIALECT_TRIAGE,
            op: OP_TRIAGE_LEAF,
            bind_mask: 0,
            args_len: 0,
            ..
        } => Some(Comb::Lf),
        TermNode::Op {
            dialect: DIALECT_TRIAGE,
            op: OP_TRIAGE_APP,
            bind_mask: 0,
            args_start,
            args_len: 2,
        } => {
            let f = pool.args[args_start as usize];
            let arg = pool.args[args_start as usize + 1];
            match pool.nodes.get(f as usize)? {
                TermNode::Op {
                    dialect: DIALECT_TRIAGE,
                    op: OP_TRIAGE_LEAF,
                    bind_mask: 0,
                    args_len: 0,
                    ..
                } => Some(Comb::Sm(Box::new(triage_term_to_comb(pool, arg)?))),
                TermNode::Op {
                    dialect: DIALECT_TRIAGE,
                    op: OP_TRIAGE_APP,
                    bind_mask: 0,
                    args_start: fs,
                    args_len: 2,
                } => {
                    let ff = pool.args[*fs as usize];
                    let a = pool.args[*fs as usize + 1];
                    if matches!(
                        pool.nodes.get(ff as usize)?,
                        TermNode::Op {
                            dialect: DIALECT_TRIAGE,
                            op: OP_TRIAGE_LEAF,
                            bind_mask: 0,
                            args_len: 0,
                            ..
                        }
                    ) {
                        let ca = triage_term_to_comb(pool, a)?;
                        let cb = triage_term_to_comb(pool, arg)?;
                        Some(Comb::Fk(Box::new(ca), Box::new(cb)))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Encodes a 32-byte BLAKE3 digest deterministically as a balanced concrete `Comb` tree
/// (each bit is `Lf` for 0, `Sm(Lf)` for 1), so content-addressed hashes serve directly as
/// ontology type names and `Pf[J]` judgment payloads.
pub fn digest_to_comb(digest: &[u8; 32]) -> crate::tree_core::Comb {
    use crate::tree_core::Comb;
    fn fold_slice(bits: &[bool]) -> Comb {
        if bits.len() == 1 {
            if bits[0] {
                Comb::Sm(Box::new(Comb::Lf))
            } else {
                Comb::Lf
            }
        } else {
            let mid = bits.len() / 2;
            Comb::Fk(
                Box::new(fold_slice(&bits[..mid])),
                Box::new(fold_slice(&bits[mid..])),
            )
        }
    }
    let mut bits = [false; 256];
    for (byte_i, &b) in digest.iter().enumerate() {
        for bit_i in 0..8 {
            bits[byte_i * 8 + bit_i] = ((b >> bit_i) & 1) != 0;
        }
    }
    fold_slice(&bits)
}

/// A theorem admitted into `VerifiedRuleBook` only after passing Verus-verified `verify_proof`.
#[derive(Clone, Debug)]
pub struct DerivedTheorem {
    pub name: String,
    pub rule_id: u32,
    pub lhs_hash: Digest32,
    pub rhs_hash: Digest32,
    pub proof_steps: usize,
}

/// Enforces strict **Axiom vs. Derived Theorem** separation on top of `RuleBook`.
///
/// - Trusted axioms are fixed at construction (`new_pure()` has zero axioms, trusting only
///   built-in kernel reductions; `from_trusted_axioms(...)` wraps an audited base rulebook).
/// - User rules can ONLY enter via `admit_derived_theorem`, which runs Verus-verified
///   `verify_proof` against the already-admitted rules before extending the active rulebook.
pub struct VerifiedRuleBook {
    active: RuleBook,
    trusted_axiom_count: usize,
    derived: Vec<DerivedTheorem>,
}

impl VerifiedRuleBook {
    /// Pure kernel rulebook with **zero** axioms (only built-in kernel reductions are trusted).
    pub fn new_pure() -> Self {
        Self {
            active: RuleBook {
                pats: TermPool::new(),
                rules: Vec::new(),
            },
            trusted_axiom_count: 0,
            derived: Vec::new(),
        }
    }

    /// Wraps an explicitly audited base axiom `RuleBook`.
    pub fn from_trusted_axioms(base: RuleBook) -> Self {
        let trusted_axiom_count = base.rules.len();
        Self {
            active: base,
            trusted_axiom_count,
            derived: Vec::new(),
        }
    }

    pub fn as_rulebook(&self) -> &RuleBook {
        &self.active
    }

    pub fn axiom_count(&self) -> usize {
        self.trusted_axiom_count
    }

    pub fn theorem_count(&self) -> usize {
        self.derived.len()
    }

    pub fn derived_theorems(&self) -> &[DerivedTheorem] {
        &self.derived
    }

    /// Verifies `proofs[root_id]` via the Verus-verified `verify_proof` kernel against the
    /// currently admitted rules, and—only on success—admits the proved equality `lhs ≡ rhs`
    /// as a derived theorem in the active rulebook.
    pub fn admit_derived_theorem(
        &mut self,
        name: impl Into<String>,
        pool: &TermPool,
        proofs: &ProofPool,
        root_id: u32,
    ) -> Result<DerivedTheorem, crate::proof::ProofError> {
        let (lhs_id, rhs_id) = crate::proof::verify_proof(&self.active, pool, proofs, root_id)?;
        let lhs_hash = hash_term_blake3(pool, lhs_id)
            .map_err(|_| crate::proof::ProofError::OutOfBounds)?;
        let rhs_hash = hash_term_blake3(pool, rhs_id)
            .map_err(|_| crate::proof::ProofError::OutOfBounds)?;

        fn copy_into(src: &TermPool, id: u32, dst: &mut TermPool) -> u32 {
            match src.nodes[id as usize] {
                TermNode::ConstI64 { val } => dst.push_leaf(TermNode::ConstI64 { val }).unwrap(),
                TermNode::ConstSym { sym } => dst.push_leaf(TermNode::ConstSym { sym }).unwrap(),
                TermNode::BVar { idx } => dst.push_leaf(TermNode::BVar { idx }).unwrap(),
                TermNode::Meta { id } => dst.push_leaf(TermNode::Meta { id }).unwrap(),
                TermNode::Ref { hash_idx } => dst.push_ref(src.hashes[hash_idx as usize]).unwrap(),
                TermNode::CycleRef { member_idx } => {
                    dst.push_leaf(TermNode::CycleRef { member_idx }).unwrap()
                }
                TermNode::Op {
                    dialect,
                    op,
                    bind_mask,
                    args_start,
                    args_len,
                } => {
                    let mut c = Vec::with_capacity(args_len as usize);
                    for k in 0..args_len {
                        let cid = src.args[(args_start + k) as usize];
                        c.push(copy_into(src, cid, dst));
                    }
                    dst.push_op(dialect, op, bind_mask, &c).unwrap()
                }
            }
        }

        let lhs_pat = copy_into(pool, lhs_id, &mut self.active.pats);
        let rhs_pat = copy_into(pool, rhs_id, &mut self.active.pats);
        let rule_id = self.active.rules.len() as u32;
        self.active.rules.push(crate::proof::AxiomRule {
            lhs: lhs_pat,
            rhs: rhs_pat,
        });
        let thm = DerivedTheorem {
            name: name.into(),
            rule_id,
            lhs_hash,
            rhs_hash,
            proof_steps: proofs.steps.len(),
        };
        self.derived.push(thm.clone());
        Ok(thm)
    }
}

/// A first-class `Pf[J]` ontology inhabitant minted by running Verus-verified `verify_proof`
/// as the native certificate-checking jet for `Pf[J]`'s guard.
#[derive(Clone, Debug)]
pub struct PfWitness {
    pub lhs_hash: Digest32,
    pub rhs_hash: Digest32,
    pub judgment: crate::tree_core::Comb,
    pub cert_comb: crate::tree_core::Comb,
    pub pf_ty: crate::tree_core::Comb,
    pub pf_val: crate::tree_core::Comb,
}

/// Runs Verus-verified `verify_proof` as the native jet for `Pf[J]`'s guard and mints
/// a tagged proof value `tagged[tagged[Lf, Sg(cert)], Pf(J)]` inhabiting `Pf[J]`.
pub fn mint_pf_witness(
    rules: &RuleBook,
    pool: &TermPool,
    proofs: &ProofPool,
    root_id: u32,
) -> Result<PfWitness, crate::proof::ProofError> {
    use crate::ontology::{check_pf_guard, pf_tag, pf_type, sg_tag, sg_type};
    use crate::tree_core::{comb_tagged, Comb};

    let (lhs_id, rhs_id) = crate::proof::verify_proof(rules, pool, proofs, root_id)?;
    let lhs_hash =
        hash_term_blake3(pool, lhs_id).map_err(|_| crate::proof::ProofError::OutOfBounds)?;
    let rhs_hash =
        hash_term_blake3(pool, rhs_id).map_err(|_| crate::proof::ProofError::OutOfBounds)?;

    let judgment = Comb::Fk(
        Box::new(digest_to_comb(&lhs_hash)),
        Box::new(digest_to_comb(&rhs_hash)),
    );
    // Certificate digest commits to (lhs_hash, rhs_hash, step_count)
    let mut cert_hasher_buf = Vec::with_capacity(72);
    cert_hasher_buf.extend_from_slice(&lhs_hash);
    cert_hasher_buf.extend_from_slice(&rhs_hash);
    cert_hasher_buf.extend_from_slice(&(proofs.steps.len() as u64).to_le_bytes());
    let mut cert_dig = [0u8; 32];
    let mut s = StrataStore::new();
    let r = s.bin(&cert_hasher_buf).unwrap();
    if let Some(d) = s.merkle_hash(r) {
        cert_dig = d;
    }
    let cert_comb = digest_to_comb(&cert_dig);

    let sg_ty = sg_type(cert_comb.clone());
    // Verify via the Verus-verified `check_pf_guard`
    let checked = check_pf_guard(&sg_ty, &judgment, true);
    debug_assert!(checked.is_some());

    let sg_name = Comb::Fk(Box::new(sg_tag()), Box::new(cert_comb.clone()));
    let sg_val = comb_tagged(Comb::Lf, sg_name);
    let pf_name = Comb::Fk(Box::new(pf_tag()), Box::new(judgment.clone()));
    let pf_val = comb_tagged(sg_val, pf_name);
    let pf_ty = pf_type(judgment.clone());

    Ok(PfWitness {
        lhs_hash,
        rhs_hash,
        judgment,
        cert_comb,
        pf_ty,
        pf_val,
    })
}

