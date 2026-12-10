use std::collections::{HashMap, HashSet, VecDeque};

use slate::{
    AttrSchema, EntityArg, FindExpr, Query, SlateDb, Term as SlateTerm, TxBuilder, TxVal, Var,
    WhereClause, ValueType,
};

use crate::cap::{PERM_READ, PERM_SCRUB, PERM_WRITE};
use crate::dialect::ProofBuilder;
use crate::proof::{
    verify_proof, ProofError, ProofPool, RuleBook, DIALECT_ARITH, DIALECT_CAP, DIALECT_CORE,
    DIALECT_TREE, DIALECT_TRIAGE, OP_ARITH_ADD, OP_ARITH_EQ, OP_ARITH_LT, OP_ARITH_MUL,
    OP_ARITH_NEG, OP_ARITH_SUB, OP_CAP_ATTEN, OP_CAP_LOAD, OP_CAP_PTR, OP_CAP_SCRUB,
    OP_CAP_STORE, OP_CORE_APP, OP_CORE_LAM, OP_TREE_APP, OP_TREE_LEAF, OP_TRIAGE_APP,
    OP_TRIAGE_LEAF,
};
use crate::term::{TermNode, TermPool};

pub type EClassId = u32;
pub type ENodeId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ENodeKey {
    ConstI64(i64),
    ConstSym(u32),
    BVar(u32),
    Op {
        dialect: u32,
        op: u32,
        bind_mask: u32,
        children: Vec<EClassId>,
    },
}

#[derive(Clone, Debug)]
pub struct ENodeRecord {
    pub id: ENodeId,
    pub term_id: u32,
    pub dialect: u32,
    pub op: u32,
    pub bind_mask: u32,
    pub orig_children: Vec<ENodeId>,
    pub kind: ENodeKind,
}

#[derive(Clone, Debug)]
pub enum ENodeKind {
    ConstI64(i64),
    ConstSym(u32),
    BVar(u32),
    Op,
}

#[derive(Clone, Debug)]
pub enum EdgeJustif {
    Axiom {
        rule_id: u32,
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
        env_nids: Vec<(u32, ENodeId)>,
    },
    Beta {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
    },
    ConstFold {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
    },
    Tree {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
    },
    Cap {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
    },
    Triage {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
    },
    Cong {
        lhs_nid: ENodeId,
        rhs_nid: ENodeId,
        child_pairs: Vec<(ENodeId, ENodeId)>,
    },
}

#[derive(Clone, Debug)]
struct ProofEdge {
    to: ENodeId,
    seq: u64,
    justif: EdgeJustif,
}

#[derive(Clone, Debug)]
struct EClassData {
    nodes: Vec<ENodeId>,
    parents: Vec<ENodeId>,
}

/// Proof-producing slotted/de-Bruijn E-Graph backed by a verified `TermPool` and
/// Nieuwenhuis-Oliveras proof forest.
pub struct EGraph {
    pub pool: TermPool,
    pub enodes: Vec<ENodeRecord>,
    uf_parent: Vec<EClassId>,
    classes: HashMap<EClassId, EClassData>,
    hashcons: HashMap<ENodeKey, ENodeId>,
    term_intern: HashMap<ENodeKey, u32>,
    pending_merges: Vec<(ENodeId, ENodeId)>,
    adj: Vec<Vec<ProofEdge>>,
    merge_seq: u64,
}

impl Default for EGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl EGraph {
    pub fn new() -> Self {
        Self {
            pool: TermPool::new(),
            enodes: Vec::new(),
            uf_parent: Vec::new(),
            classes: HashMap::new(),
            hashcons: HashMap::new(),
            term_intern: HashMap::new(),
            pending_merges: Vec::new(),
            adj: Vec::new(),
            merge_seq: 0,
        }
    }

    pub fn find(&self, mut id: EClassId) -> EClassId {
        while self.uf_parent[id as usize] != id {
            id = self.uf_parent[id as usize];
        }
        id
    }

    fn find_mut(&mut self, id: EClassId) -> EClassId {
        let root = self.find(id);
        let mut cur = id;
        while self.uf_parent[cur as usize] != root {
            let next = self.uf_parent[cur as usize];
            self.uf_parent[cur as usize] = root;
            cur = next;
        }
        root
    }

    fn alloc_term_leaf(&mut self, key: ENodeKey, node: TermNode) -> u32 {
        if let Some(&tid) = self.term_intern.get(&key) {
            return tid;
        }
        let tid = self.pool.push_leaf(node).expect("TermPool leaf capacity exceeded");
        self.term_intern.insert(key, tid);
        tid
    }

    fn alloc_term_op(&mut self, dialect: u32, op: u32, bind_mask: u32, child_tids: &[u32]) -> u32 {
        let key = ENodeKey::Op {
            dialect,
            op,
            bind_mask,
            children: child_tids.to_vec(),
        };
        if let Some(&tid) = self.term_intern.get(&key) {
            return tid;
        }
        let tid = self
            .pool
            .push_op(dialect, op, bind_mask, child_tids)
            .expect("TermPool op capacity exceeded");
        self.term_intern.insert(key, tid);
        tid
    }

    fn canonical_key_for_record(&mut self, rec: &ENodeRecord) -> ENodeKey {
        match rec.kind {
            ENodeKind::ConstI64(v) => ENodeKey::ConstI64(v),
            ENodeKind::ConstSym(s) => ENodeKey::ConstSym(s),
            ENodeKind::BVar(i) => ENodeKey::BVar(i),
            ENodeKind::Op => {
                let mut children = Vec::with_capacity(rec.orig_children.len());
                for &cnid in &rec.orig_children {
                    children.push(self.find_mut(cnid));
                }
                ENodeKey::Op {
                    dialect: rec.dialect,
                    op: rec.op,
                    bind_mask: rec.bind_mask,
                    children,
                }
            }
        }
    }

    fn add_node_with_term(
        &mut self,
        key: ENodeKey,
        term_id: u32,
        dialect: u32,
        op: u32,
        bind_mask: u32,
        orig_children: Vec<ENodeId>,
        kind: ENodeKind,
    ) -> ENodeId {
        if let Some(&existing) = self.hashcons.get(&key) {
            // Even if canonical key already exists, if `term_id` differs from `existing`'s term_id
            // (e.g. congruence over already-merged children!), reuse an existing node in the same
            // class if one already has `term_id`; otherwise create a concrete ENode and merge via Cong.
            if self.enodes[existing as usize].term_id == term_id {
                return existing;
            }
            let cls = self.find_mut(existing);
            if let Some(cd) = self.classes.get(&cls) {
                for &cand in &cd.nodes {
                    if self.enodes[cand as usize].term_id == term_id {
                        return cand;
                    }
                }
            }
            let nid = self.push_raw_enode(term_id, dialect, op, bind_mask, orig_children.clone(), kind);
            let pairs: Vec<(ENodeId, ENodeId)> = self.enodes[existing as usize]
                .orig_children
                .iter()
                .copied()
                .zip(orig_children)
                .collect();
            self.union_with_justif(
                existing,
                nid,
                EdgeJustif::Cong {
                    lhs_nid: existing,
                    rhs_nid: nid,
                    child_pairs: pairs,
                },
            );
            return nid;
        }
        let nid = self.push_raw_enode(term_id, dialect, op, bind_mask, orig_children, kind);
        self.hashcons.insert(key, nid);
        nid
    }

    fn push_raw_enode(
        &mut self,
        term_id: u32,
        dialect: u32,
        op: u32,
        bind_mask: u32,
        orig_children: Vec<ENodeId>,
        kind: ENodeKind,
    ) -> ENodeId {
        let nid = self.enodes.len() as ENodeId;
        self.uf_parent.push(nid);
        self.adj.push(Vec::new());
        let rec = ENodeRecord {
            id: nid,
            term_id,
            dialect,
            op,
            bind_mask,
            orig_children: orig_children.clone(),
            kind,
        };
        self.enodes.push(rec);
        let mut parent_classes = HashSet::new();
        for &cnid in &orig_children {
            let cc = self.find_mut(cnid);
            if parent_classes.insert(cc) {
                if let Some(cd) = self.classes.get_mut(&cc) {
                    cd.parents.push(nid);
                }
            }
        }
        self.classes.insert(
            nid,
            EClassData {
                nodes: vec![nid],
                parents: Vec::new(),
            },
        );
        nid
    }

    pub fn add_i64(&mut self, val: i64) -> ENodeId {
        let key = ENodeKey::ConstI64(val);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::ConstI64 { val });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::ConstI64(val))
    }

    pub fn add_sym(&mut self, sym: u32) -> ENodeId {
        let key = ENodeKey::ConstSym(sym);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::ConstSym { sym });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::ConstSym(sym))
    }

    pub fn add_bvar(&mut self, idx: u32) -> ENodeId {
        let key = ENodeKey::BVar(idx);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::BVar { idx });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::BVar(idx))
    }

    pub fn add_op(&mut self, dialect: u32, op: u32, bind_mask: u32, children: &[ENodeId]) -> ENodeId {
        let child_tids: Vec<u32> = children
            .iter()
            .map(|&nid| self.enodes[nid as usize].term_id)
            .collect();
        let tid = self.alloc_term_op(dialect, op, bind_mask, &child_tids);
        let canon_children: Vec<EClassId> = children.iter().map(|&nid| self.find_mut(nid)).collect();
        let key = ENodeKey::Op {
            dialect,
            op,
            bind_mask,
            children: canon_children,
        };
        self.add_node_with_term(
            key,
            tid,
            dialect,
            op,
            bind_mask,
            children.to_vec(),
            ENodeKind::Op,
        )
    }

    /// Imports an arbitrary concrete AST from `src_pool[id]` into the e-graph, returning its `ENodeId`.
    pub fn add_term(&mut self, src_pool: &TermPool, id: u32) -> ENodeId {
        let mut memo = HashMap::new();
        self.add_term_rec(src_pool, id, &mut memo)
    }

    fn add_term_rec(
        &mut self,
        src_pool: &TermPool,
        id: u32,
        memo: &mut HashMap<u32, ENodeId>,
    ) -> ENodeId {
        if let Some(&nid) = memo.get(&id) {
            return nid;
        }
        let nid = match src_pool.nodes[id as usize] {
            TermNode::ConstI64 { val } => self.add_i64(val),
            TermNode::ConstSym { sym } => self.add_sym(sym),
            TermNode::BVar { idx } => self.add_bvar(idx),
            TermNode::Meta { id: mid } => panic!("cannot add pattern Meta({}) as concrete e-node", mid),
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let mut children = Vec::with_capacity(args_len as usize);
                for k in 0..(args_len as usize) {
                    let cid = src_pool.args[(args_start as usize) + k];
                    children.push(self.add_term_rec(src_pool, cid, memo));
                }
                self.add_op(dialect, op, bind_mask, &children)
            }
        };
        memo.insert(id, nid);
        nid
    }

    pub fn union_with_justif(&mut self, a: ENodeId, b: ENodeId, justif: EdgeJustif) -> bool {
        let ra = self.find_mut(a);
        let rb = self.find_mut(b);
        if ra == rb {
            return false;
        }
        self.merge_seq += 1;
        let seq = self.merge_seq;
        self.adj[a as usize].push(ProofEdge {
            to: b,
            seq,
            justif: justif.clone(),
        });
        self.adj[b as usize].push(ProofEdge {
            to: a,
            seq,
            justif,
        });

        // Merge smaller class into larger class.
        let (keep, drop) = if self.classes[&ra].nodes.len() >= self.classes[&rb].nodes.len() {
            (ra, rb)
        } else {
            (rb, ra)
        };
        self.uf_parent[drop as usize] = keep;
        let drop_data = self.classes.remove(&drop).unwrap();
        let keep_data = self.classes.get_mut(&keep).unwrap();
        keep_data.nodes.extend(drop_data.nodes);
        keep_data.parents.extend(drop_data.parents);
        self.pending_merges.push((a, b));
        true
    }

    /// Restores the congruence invariant after unions (`Cong` edges recorded cleanly).
    /// Returns `true` if any congruence union occurred.
    pub fn rebuild(&mut self) -> bool {
        let mut any_union = false;
        while !self.pending_merges.is_empty() {
            let todo = std::mem::take(&mut self.pending_merges);
            let mut work_classes = HashSet::new();
            for (a, _) in todo {
                work_classes.insert(self.find_mut(a));
            }
            let mut parent_nids = Vec::new();
            for c in work_classes {
                if let Some(cd) = self.classes.get(&c) {
                    parent_nids.extend(cd.parents.iter().copied());
                }
            }
            for pnid in parent_nids {
                let rec = self.enodes[pnid as usize].clone();
                let key = self.canonical_key_for_record(&rec);
                if let Some(&existing) = self.hashcons.get(&key) {
                    if self.find_mut(existing) != self.find_mut(pnid) {
                        let pairs: Vec<(ENodeId, ENodeId)> = self.enodes[existing as usize]
                            .orig_children
                            .iter()
                            .copied()
                            .zip(rec.orig_children.iter().copied())
                            .collect();
                        if self.union_with_justif(
                            existing,
                            pnid,
                            EdgeJustif::Cong {
                                lhs_nid: existing,
                                rhs_nid: pnid,
                                child_pairs: pairs,
                            },
                        ) {
                            any_union = true;
                        }
                    }
                } else {
                    self.hashcons.insert(key, pnid);
                }
            }
        }
        any_union
    }

    /// Matches `pat_pool[pat_id]` against `eclass` (concrete `ENode` witnesses), returning
    /// `(matched_root_nid, env_bindings)` where `env_bindings` maps `meta_id -> ENodeId`.
    pub fn ematch_in_class(
        &self,
        pat_pool: &TermPool,
        pat_id: u32,
        class_id: EClassId,
        env: &HashMap<u32, ENodeId>,
    ) -> Vec<(ENodeId, HashMap<u32, ENodeId>)> {
        let root_c = self.find(class_id);
        match pat_pool.nodes[pat_id as usize] {
            TermNode::Meta { id: mid } => {
                if let Some(&bound_nid) = env.get(&mid) {
                    if self.find(bound_nid) == root_c {
                        vec![(bound_nid, env.clone())]
                    } else {
                        Vec::new()
                    }
                } else {
                    // Pick the first representative node in `root_c` as concrete witness!
                    if let Some(cd) = self.classes.get(&root_c) {
                        if let Some(&rep) = cd.nodes.first() {
                            let mut next_env = env.clone();
                            next_env.insert(mid, rep);
                            return vec![(rep, next_env)];
                        }
                    }
                    Vec::new()
                }
            }
            TermNode::ConstI64 { val } => {
                let mut out = Vec::new();
                if let Some(cd) = self.classes.get(&root_c) {
                    for &nid in &cd.nodes {
                        if matches!(self.enodes[nid as usize].kind, ENodeKind::ConstI64(v) if v == val) {
                            out.push((nid, env.clone()));
                        }
                    }
                }
                out
            }
            TermNode::ConstSym { sym } => {
                let mut out = Vec::new();
                if let Some(cd) = self.classes.get(&root_c) {
                    for &nid in &cd.nodes {
                        if matches!(self.enodes[nid as usize].kind, ENodeKind::ConstSym(s) if s == sym) {
                            out.push((nid, env.clone()));
                        }
                    }
                }
                out
            }
            TermNode::BVar { idx } => {
                let mut out = Vec::new();
                if let Some(cd) = self.classes.get(&root_c) {
                    for &nid in &cd.nodes {
                        if matches!(self.enodes[nid as usize].kind, ENodeKind::BVar(i) if i == idx) {
                            out.push((nid, env.clone()));
                        }
                    }
                }
                out
            }
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let mut out = Vec::new();
                if let Some(cd) = self.classes.get(&root_c) {
                    for &nid in &cd.nodes {
                        let rec = &self.enodes[nid as usize];
                        if matches!(rec.kind, ENodeKind::Op)
                            && rec.dialect == dialect
                            && rec.op == op
                            && rec.bind_mask == bind_mask
                            && rec.orig_children.len() == args_len as usize
                        {
                            let mut states = vec![(Vec::with_capacity(args_len as usize), env.clone())];
                            for k in 0..(args_len as usize) {
                                let pat_c = pat_pool.args[(args_start as usize) + k];
                                let child_c = self.find(rec.orig_children[k]);
                                let mut next_states = Vec::new();
                                for (matched_children, cur_env) in states {
                                    for (mc_nid, next_env) in
                                        self.ematch_in_class(pat_pool, pat_c, child_c, &cur_env)
                                    {
                                        let mut mc = matched_children.clone();
                                        mc.push(mc_nid);
                                        next_states.push((mc, next_env));
                                    }
                                }
                                states = next_states;
                                if states.is_empty() {
                                    break;
                                }
                            }
                            for (matched_children, final_env) in states {
                                out.push((nid, final_env.clone()));
                                let _ = matched_children;
                            }
                        }
                    }
                }
                out
            }
        }
    }

    /// Instantiates a pattern AST `pat_pool[pat_id]` into the e-graph using `env` (`meta -> ENodeId`),
    /// returning a concrete `ENodeId` whose `term_id` matches `pat_pool[pat_id]` syntactically!
    pub fn instantiate_pattern(
        &mut self,
        pat_pool: &TermPool,
        pat_id: u32,
        env: &HashMap<u32, ENodeId>,
    ) -> ENodeId {
        match pat_pool.nodes[pat_id as usize] {
            TermNode::Meta { id: mid } => env[&mid],
            TermNode::ConstI64 { val } => self.add_i64(val),
            TermNode::ConstSym { sym } => self.add_sym(sym),
            TermNode::BVar { idx } => self.add_bvar(idx),
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let mut children = Vec::with_capacity(args_len as usize);
                for k in 0..(args_len as usize) {
                    let pc = pat_pool.args[(args_start as usize) + k];
                    children.push(self.instantiate_pattern(pat_pool, pc, env));
                }
                self.add_op(dialect, op, bind_mask, &children)
            }
        }
    }

    /// Runs equality saturation up to `max_iters` with default node budget (4096 e-nodes).
    pub fn saturate(&mut self, rules: &RuleBook, max_iters: usize) -> usize {
        self.saturate_with_budget(rules, max_iters, 4096)
    }

    /// Runs equality saturation up to `max_iters` and `max_enodes` over `rules` + built-in
    /// `ConstFold`, `BetaReduce`, and `TreeReduce` rules!
    pub fn saturate_with_budget(
        &mut self,
        rules: &RuleBook,
        max_iters: usize,
        max_enodes: usize,
    ) -> usize {
        let mut total_merges = 0usize;
        for _ in 0..max_iters {
            if self.enodes.len() >= max_enodes {
                break;
            }
            let mut merges_this_iter = 0usize;
            let class_ids: Vec<EClassId> = self.classes.keys().copied().collect();

            // 1. Apply all RuleBook axioms via e-matching.
            let mut pending_axioms: Vec<(u32, u32, u32, HashMap<u32, ENodeId>, ENodeId)> = Vec::new();
            for (rule_idx, rule) in rules.rules.iter().enumerate() {
                if pending_axioms.len() >= max_enodes {
                    break;
                }
                let empty_env = HashMap::new();
                for &cid in &class_ids {
                    for (matched_nid, env) in
                        self.ematch_in_class(&rules.pats, rule.lhs, cid, &empty_env)
                    {
                        pending_axioms.push((rule_idx as u32, rule.lhs, rule.rhs, env, matched_nid));
                        if pending_axioms.len() >= max_enodes {
                            break;
                        }
                    }
                    if pending_axioms.len() >= max_enodes {
                        break;
                    }
                }
            }
            for (rule_id, pat_lhs, pat_rhs, env, matched_nid) in pending_axioms {
                if self.enodes.len() >= max_enodes {
                    break;
                }
                // Materialize exact syntactic LHS & RHS using the same concrete `env` witnesses!
                let lhs_inst = self.instantiate_pattern(&rules.pats, pat_lhs, &env);
                if self.find_mut(lhs_inst) != self.find_mut(matched_nid) {
                    continue;
                }
                let rhs_inst = self.instantiate_pattern(&rules.pats, pat_rhs, &env);
                let mut env_vec: Vec<(u32, ENodeId)> = env.into_iter().collect();
                env_vec.sort_by_key(|&(m, _)| m);
                if self.union_with_justif(
                    lhs_inst,
                    rhs_inst,
                    EdgeJustif::Axiom {
                        rule_id,
                        lhs_nid: lhs_inst,
                        rhs_nid: rhs_inst,
                        env_nids: env_vec,
                    },
                ) {
                    merges_this_iter += 1;
                }
            }

            // 2. Apply built-in verified semantic reductions: ConstFold, BetaReduce, TreeReduce!
            let n_enodes = self.enodes.len();
            for nid_u in 0..n_enodes {
                if self.enodes.len() >= max_enodes {
                    break;
                }
                let nid = nid_u as ENodeId;
                let rec = self.enodes[nid_u].clone();
                if !matches!(rec.kind, ENodeKind::Op) {
                    continue;
                }
                // 2a. Arith ConstFold
                if rec.dialect == DIALECT_ARITH && rec.bind_mask == 0 {
                    if rec.op == OP_ARITH_NEG && rec.orig_children.len() == 1 {
                        let c0 = self.find_mut(rec.orig_children[0]);
                        if let Some(a_nid) = self.find_const_i64_in_class(c0) {
                            let ENodeKind::ConstI64(av) = self.enodes[a_nid as usize].kind else {
                                unreachable!()
                            };
                            if let Some(neg) = av.checked_neg() {
                                let lhs_nid = self.add_op(DIALECT_ARITH, OP_ARITH_NEG, 0, &[a_nid]);
                                let rhs_nid = self.add_i64(neg);
                                if self.find_mut(lhs_nid) == self.find_mut(nid)
                                    && self.union_with_justif(
                                        lhs_nid,
                                        rhs_nid,
                                        EdgeJustif::ConstFold { lhs_nid, rhs_nid },
                                    )
                                {
                                    merges_this_iter += 1;
                                }
                            }
                        }
                    } else if rec.orig_children.len() == 2 {
                        let c0 = self.find_mut(rec.orig_children[0]);
                        let c1 = self.find_mut(rec.orig_children[1]);
                        if let (Some(a_nid), Some(b_nid)) =
                            (self.find_const_i64_in_class(c0), self.find_const_i64_in_class(c1))
                        {
                            let ENodeKind::ConstI64(av) = self.enodes[a_nid as usize].kind else {
                                unreachable!()
                            };
                            let ENodeKind::ConstI64(bv) = self.enodes[b_nid as usize].kind else {
                                unreachable!()
                            };
                            let folded = match rec.op {
                                OP_ARITH_ADD => av.checked_add(bv),
                                OP_ARITH_SUB => av.checked_sub(bv),
                                OP_ARITH_MUL => av.checked_mul(bv),
                                OP_ARITH_EQ => Some(if av == bv { 1 } else { 0 }),
                                OP_ARITH_LT => Some(if av < bv { 1 } else { 0 }),
                                _ => None,
                            };
                            if let Some(res) = folded {
                                let lhs_nid = self.add_op(DIALECT_ARITH, rec.op, 0, &[a_nid, b_nid]);
                                let rhs_nid = self.add_i64(res);
                                if self.find_mut(lhs_nid) == self.find_mut(nid)
                                    && self.union_with_justif(
                                        lhs_nid,
                                        rhs_nid,
                                        EdgeJustif::ConstFold { lhs_nid, rhs_nid },
                                    )
                                {
                                    merges_this_iter += 1;
                                }
                            }
                        }
                    }
                }
                // 2b. Core BetaReduce: (λ body) arg -> subst(body, arg, 0)
                if rec.dialect == DIALECT_CORE
                    && rec.op == OP_CORE_APP
                    && rec.bind_mask == 0
                    && rec.orig_children.len() == 2
                {
                    let fun_c = self.find_mut(rec.orig_children[0]);
                    let arg_nid = rec.orig_children[1];
                    let lam_nids: Vec<ENodeId> = self.classes[&fun_c]
                        .nodes
                        .iter()
                        .copied()
                        .filter(|&ln| {
                            let r = &self.enodes[ln as usize];
                            matches!(r.kind, ENodeKind::Op)
                                && r.dialect == DIALECT_CORE
                                && r.op == OP_CORE_LAM
                                && r.bind_mask == 1
                                && r.orig_children.len() == 1
                        })
                        .collect();
                    for lam_nid in lam_nids {
                        let lhs_nid = self.add_op(DIALECT_CORE, OP_CORE_APP, 0, &[lam_nid, arg_nid]);
                        if self.find_mut(lhs_nid) != self.find_mut(nid) {
                            continue;
                        }
                        let body_nid = self.enodes[lam_nid as usize].orig_children[0];
                        let body_tid = self.enodes[body_nid as usize].term_id;
                        let arg_tid = self.enodes[arg_nid as usize].term_id;
                        if let Some(out_tid) = self.pool.subst_bvar(body_tid, arg_tid, 0, 0) {
                            let out_nid = self.add_term(&self.pool.clone(), out_tid);
                            if self.union_with_justif(
                                lhs_nid,
                                out_nid,
                                EdgeJustif::Beta {
                                    lhs_nid,
                                    rhs_nid: out_nid,
                                },
                            ) {
                                merges_this_iter += 1;
                            }
                        }
                    }
                }
                // 2c. Tree Calculus (Δ) TreeReduce: ((Δ a) y) z
                if rec.dialect == DIALECT_TREE
                    && rec.op == OP_TREE_APP
                    && rec.bind_mask == 0
                    && rec.orig_children.len() == 2
                {
                    merges_this_iter += self.try_tree_reduce_enode(nid);
                }
                // 2d. 5-Rule Triage Calculus (▽) TriageReduce
                if rec.dialect == DIALECT_TRIAGE
                    && rec.op == OP_TRIAGE_APP
                    && rec.bind_mask == 0
                    && rec.orig_children.len() == 2
                {
                    merges_this_iter += self.try_triage_reduce_enode(nid);
                }
                // 2e. Twizzler Capability Reductions (DIALECT_CAP)
                if rec.dialect == DIALECT_CAP && rec.bind_mask == 0 {
                    merges_this_iter += self.try_cap_reduce_enode(nid);
                }
            }

            let rebuilt_merges = self.rebuild();
            total_merges += merges_this_iter;
            if merges_this_iter == 0 && !rebuilt_merges {
                break;
            }
        }
        total_merges
    }

    fn try_cap_reduce_enode(&mut self, nid: ENodeId) -> usize {
        let mut merges = 0usize;
        let rec = self.enodes[nid as usize].clone();
        match (rec.op, rec.orig_children.as_slice()) {
            // Rule 1: atten(cap_ptr(o, off, sp, p, g), so, ss, rp) -> cap_ptr(o, off + so, ss, rp, g)
            (OP_CAP_ATTEN, &[c_arg, so_arg, ss_arg, rp_arg]) => {
                let c_cls = self.find_mut(c_arg);
                let so_cls = self.find_mut(so_arg);
                let ss_cls = self.find_mut(ss_arg);
                let rp_cls = self.find_mut(rp_arg);
                let (Some(so_nid), Some(ss_nid), Some(rp_nid)) = (
                    self.find_const_i64_in_class(so_cls),
                    self.find_const_i64_in_class(ss_cls),
                    self.find_const_i64_in_class(rp_cls),
                ) else {
                    return 0;
                };
                let (
                    ENodeKind::ConstI64(so),
                    ENodeKind::ConstI64(ss),
                    ENodeKind::ConstI64(rp),
                ) = (
                    self.enodes[so_nid as usize].kind.clone(),
                    self.enodes[ss_nid as usize].kind.clone(),
                    self.enodes[rp_nid as usize].kind.clone(),
                )
                else {
                    return 0;
                };
                if so < 0 || ss < 0 || rp < 0 || rp > 31 {
                    return 0;
                }
                let cap_nids: Vec<ENodeId> = self.classes[&c_cls].nodes.clone();
                for cnid in cap_nids {
                    if let Some((o, off, sp, p, g)) = self.as_cap_ptr_enode(cnid) {
                        if ((rp as u32) & p) == (rp as u32)
                            && so <= sp as i64
                            && ss <= (sp as i64) - so
                            && (off as i64) + so <= u32::MAX as i64
                        {
                            let lhs_nid = self.add_op(
                                DIALECT_CAP,
                                OP_CAP_ATTEN,
                                0,
                                &[cnid, so_nid, ss_nid, rp_nid],
                            );
                            if self.find_mut(lhs_nid) != self.find_mut(nid) {
                                continue;
                            }
                            let rhs_nid =
                                self.add_cap_ptr_enode(o, (off as i64 + so) as u32, ss as u32, rp as u32, g);
                            if self.union_with_justif(
                                lhs_nid,
                                rhs_nid,
                                EdgeJustif::Cap { lhs_nid, rhs_nid },
                            ) {
                                merges += 1;
                            }
                        }
                    }
                }
            }
            // Rule 2, 3, 4: load(mem, cap, idx)
            (OP_CAP_LOAD, &[mem_arg, cap_arg, idx_arg]) => {
                let mem_cls = self.find_mut(mem_arg);
                let cap_cls = self.find_mut(cap_arg);
                let idx_cls = self.find_mut(idx_arg);
                let Some(idx_nid) = self.find_const_i64_in_class(idx_cls) else {
                    return 0;
                };
                let ENodeKind::ConstI64(idx) = self.enodes[idx_nid as usize].kind else {
                    return 0;
                };
                let mem_rep = self.classes[&mem_cls].nodes[0];

                // Rule 2: load(mem, atten(c, so, ss, rp), idx) -> load(mem, c, so + idx)
                let atten_nids: Vec<ENodeId> = self.classes[&cap_cls]
                    .nodes
                    .iter()
                    .copied()
                    .filter(|&id| {
                        let r = &self.enodes[id as usize];
                        matches!(r.kind, ENodeKind::Op)
                            && r.dialect == DIALECT_CAP
                            && r.op == OP_CAP_ATTEN
                            && r.orig_children.len() == 4
                    })
                    .collect();
                for anid in atten_nids {
                    let ach = self.enodes[anid as usize].orig_children.clone();
                    let so_cls = self.find_mut(ach[1]);
                    let ss_cls = self.find_mut(ach[2]);
                    let rp_cls = self.find_mut(ach[3]);
                    if let (Some(so_n), Some(ss_n), Some(rp_n)) = (
                        self.find_const_i64_in_class(so_cls),
                        self.find_const_i64_in_class(ss_cls),
                        self.find_const_i64_in_class(rp_cls),
                    ) {
                        if let (
                            ENodeKind::ConstI64(so),
                            ENodeKind::ConstI64(ss),
                            ENodeKind::ConstI64(rp),
                        ) = (
                            self.enodes[so_n as usize].kind.clone(),
                            self.enodes[ss_n as usize].kind.clone(),
                            self.enodes[rp_n as usize].kind.clone(),
                        ) {
                            if 0 <= so
                                && so <= u32::MAX as i64
                                && 0 <= ss
                                && ss <= u32::MAX as i64
                                && 0 <= rp
                                && rp <= 31
                                && ((rp as u32) & PERM_READ) != 0
                                && 0 <= idx
                                && idx < ss
                            {
                                let exact_atten = self.add_op(
                                    DIALECT_CAP,
                                    OP_CAP_ATTEN,
                                    0,
                                    &[ach[0], so_n, ss_n, rp_n],
                                );
                                let lhs_nid = self.add_op(
                                    DIALECT_CAP,
                                    OP_CAP_LOAD,
                                    0,
                                    &[mem_rep, exact_atten, idx_nid],
                                );
                                if self.find_mut(lhs_nid) == self.find_mut(nid) {
                                    let ridx_n = self.add_i64(so + idx);
                                    let rhs_nid = self.add_op(
                                        DIALECT_CAP,
                                        OP_CAP_LOAD,
                                        0,
                                        &[mem_rep, ach[0], ridx_n],
                                    );
                                    if self.union_with_justif(
                                        lhs_nid,
                                        rhs_nid,
                                        EdgeJustif::Cap { lhs_nid, rhs_nid },
                                    ) {
                                        merges += 1;
                                    }
                                }
                            }
                        }
                    }
                }

                // Rule 3 & 4: load(store(inner_mem, c1, i1, val), c2, idx)
                let store_nids: Vec<ENodeId> = self.classes[&mem_cls]
                    .nodes
                    .iter()
                    .copied()
                    .filter(|&id| {
                        let r = &self.enodes[id as usize];
                        matches!(r.kind, ENodeKind::Op)
                            && r.dialect == DIALECT_CAP
                            && r.op == OP_CAP_STORE
                            && r.orig_children.len() == 4
                    })
                    .collect();
                let cap2_nids: Vec<ENodeId> = self.classes[&cap_cls].nodes.clone();
                for snid in store_nids {
                    let sch = self.enodes[snid as usize].orig_children.clone();
                    let c1_cls = self.find_mut(sch[1]);
                    let i1_cls = self.find_mut(sch[2]);
                    let Some(i1_nid) = self.find_const_i64_in_class(i1_cls) else {
                        continue;
                    };
                    let ENodeKind::ConstI64(i1) = self.enodes[i1_nid as usize].kind else {
                        continue;
                    };
                    let c1_nids: Vec<ENodeId> = self.classes[&c1_cls].nodes.clone();
                    for &c1n in &c1_nids {
                        let Some((o1, off1, sp1, p1, g1)) = self.as_cap_ptr_enode(c1n) else {
                            continue;
                        };
                        if (p1 & PERM_WRITE) == 0 || i1 < 0 || i1 >= sp1 as i64 {
                            continue;
                        }
                        for &c2n in &cap2_nids {
                            let Some((o2, off2, sp2, p2, g2)) = self.as_cap_ptr_enode(c2n) else {
                                continue;
                            };
                            if (p2 & PERM_READ) == 0 || idx < 0 || idx >= sp2 as i64 {
                                continue;
                            }
                            let exact_store = self.add_op(
                                DIALECT_CAP,
                                OP_CAP_STORE,
                                0,
                                &[sch[0], c1n, i1_nid, sch[3]],
                            );
                            let lhs_nid = self.add_op(
                                DIALECT_CAP,
                                OP_CAP_LOAD,
                                0,
                                &[exact_store, c2n, idx_nid],
                            );
                            if self.find_mut(lhs_nid) != self.find_mut(nid) {
                                continue;
                            }
                            if o1 == o2
                                && g1 == g2
                                && off1 <= off2
                                && (off2 as i64) + (sp2 as i64) <= (off1 as i64) + (sp1 as i64)
                                && (off1 as i64) + i1 == (off2 as i64) + idx
                            {
                                let rhs_nid = sch[3];
                                if self.union_with_justif(
                                    lhs_nid,
                                    rhs_nid,
                                    EdgeJustif::Cap { lhs_nid, rhs_nid },
                                ) {
                                    merges += 1;
                                }
                            } else if o1 != o2 || ((off1 as i64) + i1 != (off2 as i64) + idx) {
                                let rhs_nid = self.add_op(
                                    DIALECT_CAP,
                                    OP_CAP_LOAD,
                                    0,
                                    &[sch[0], c2n, idx_nid],
                                );
                                if self.union_with_justif(
                                    lhs_nid,
                                    rhs_nid,
                                    EdgeJustif::Cap { lhs_nid, rhs_nid },
                                ) {
                                    merges += 1;
                                }
                            }
                        }
                    }
                }
            }
            // Rule 5: scrub(store(inner_mem, c1, i1, val), c2) -> scrub(inner_mem, c2)
            (OP_CAP_SCRUB, &[mem_arg, scrub_cap_arg]) => {
                let mem_cls = self.find_mut(mem_arg);
                let sc_cls = self.find_mut(scrub_cap_arg);
                let store_nids: Vec<ENodeId> = self.classes[&mem_cls]
                    .nodes
                    .iter()
                    .copied()
                    .filter(|&id| {
                        let r = &self.enodes[id as usize];
                        matches!(r.kind, ENodeKind::Op)
                            && r.dialect == DIALECT_CAP
                            && r.op == OP_CAP_STORE
                            && r.orig_children.len() == 4
                    })
                    .collect();
                let c2_nids: Vec<ENodeId> = self.classes[&sc_cls].nodes.clone();
                for snid in store_nids {
                    let sch = self.enodes[snid as usize].orig_children.clone();
                    let c1_cls = self.find_mut(sch[1]);
                    let i1_cls = self.find_mut(sch[2]);
                    let Some(i1_nid) = self.find_const_i64_in_class(i1_cls) else {
                        continue;
                    };
                    let ENodeKind::ConstI64(i1) = self.enodes[i1_nid as usize].kind else {
                        continue;
                    };
                    let c1_nids: Vec<ENodeId> = self.classes[&c1_cls].nodes.clone();
                    for &c1n in &c1_nids {
                        let Some((o1, off1, sp1, p1, _g1)) = self.as_cap_ptr_enode(c1n) else {
                            continue;
                        };
                        if (p1 & PERM_WRITE) == 0 || i1 < 0 || i1 >= sp1 as i64 {
                            continue;
                        }
                        for &c2n in &c2_nids {
                            let Some((o2, off2, sp2, p2, _g2)) = self.as_cap_ptr_enode(c2n) else {
                                continue;
                            };
                            if o1 == o2
                                && off2 == 0
                                && (p2 & PERM_SCRUB) != 0
                                && (off1 as i64) + i1 < sp2 as i64
                            {
                                let exact_store = self.add_op(
                                    DIALECT_CAP,
                                    OP_CAP_STORE,
                                    0,
                                    &[sch[0], c1n, i1_nid, sch[3]],
                                );
                                let lhs_nid =
                                    self.add_op(DIALECT_CAP, OP_CAP_SCRUB, 0, &[exact_store, c2n]);
                                if self.find_mut(lhs_nid) != self.find_mut(nid) {
                                    continue;
                                }
                                let rhs_nid =
                                    self.add_op(DIALECT_CAP, OP_CAP_SCRUB, 0, &[sch[0], c2n]);
                                if self.union_with_justif(
                                    lhs_nid,
                                    rhs_nid,
                                    EdgeJustif::Cap { lhs_nid, rhs_nid },
                                ) {
                                    merges += 1;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        merges
    }

    fn as_cap_ptr_enode(&self, nid: ENodeId) -> Option<(u32, u32, u32, u32, u32)> {
        let r = &self.enodes[nid as usize];
        if !matches!(r.kind, ENodeKind::Op)
            || r.dialect != DIALECT_CAP
            || r.op != OP_CAP_PTR
            || r.bind_mask != 0
            || r.orig_children.len() != 5
        {
            return None;
        }
        let val_of = |cnid: ENodeId| -> Option<i64> {
            let cls = self.find(cnid);
            let n = self.find_const_i64_in_class(cls)?;
            if let ENodeKind::ConstI64(v) = self.enodes[n as usize].kind {
                Some(v)
            } else {
                None
            }
        };
        let o = val_of(r.orig_children[0])?;
        let off = val_of(r.orig_children[1])?;
        let sp = val_of(r.orig_children[2])?;
        let p = val_of(r.orig_children[3])?;
        let g = val_of(r.orig_children[4])?;
        if 0 <= o
            && o <= u32::MAX as i64
            && 0 <= off
            && off <= u32::MAX as i64
            && 0 <= sp
            && sp <= u32::MAX as i64
            && 0 <= p
            && p <= 31
            && 1 <= g
            && g <= u32::MAX as i64
        {
            // Ensure the children are literally ConstI64 (not nested exprs) so `check_cap_reduce` agrees.
            if matches!(self.enodes[r.orig_children[0] as usize].kind, ENodeKind::ConstI64(_))
                && matches!(self.enodes[r.orig_children[1] as usize].kind, ENodeKind::ConstI64(_))
                && matches!(self.enodes[r.orig_children[2] as usize].kind, ENodeKind::ConstI64(_))
                && matches!(self.enodes[r.orig_children[3] as usize].kind, ENodeKind::ConstI64(_))
                && matches!(self.enodes[r.orig_children[4] as usize].kind, ENodeKind::ConstI64(_))
            {
                return Some((o as u32, off as u32, sp as u32, p as u32, g as u32));
            }
        }
        None
    }

    fn add_cap_ptr_enode(&mut self, o: u32, off: u32, sp: u32, p: u32, g: u32) -> ENodeId {
        let a0 = self.add_i64(o as i64);
        let a1 = self.add_i64(off as i64);
        let a2 = self.add_i64(sp as i64);
        let a3 = self.add_i64(p as i64);
        let a4 = self.add_i64(g as i64);
        self.add_op(DIALECT_CAP, OP_CAP_PTR, 0, &[a0, a1, a2, a3, a4])
    }

    fn find_const_i64_in_class(&self, class_id: EClassId) -> Option<ENodeId> {
        self.classes.get(&class_id).and_then(|cd| {
            cd.nodes
                .iter()
                .copied()
                .find(|&nid| matches!(self.enodes[nid as usize].kind, ENodeKind::ConstI64(_)))
        })
    }

    fn is_tree_leaf_enode(&self, nid: ENodeId) -> bool {
        let r = &self.enodes[nid as usize];
        matches!(r.kind, ENodeKind::Op)
            && r.dialect == DIALECT_TREE
            && r.op == OP_TREE_LEAF
            && r.bind_mask == 0
            && r.orig_children.is_empty()
    }

    fn try_tree_reduce_enode(&mut self, z_app_nid: ENodeId) -> usize {
        let mut merges = 0usize;
        let f2_c = self.find_mut(self.enodes[z_app_nid as usize].orig_children[0]);
        let z_nid = self.enodes[z_app_nid as usize].orig_children[1];
        let f2_nids: Vec<ENodeId> = self.classes[&f2_c]
            .nodes
            .iter()
            .copied()
            .filter(|&id| {
                let r = &self.enodes[id as usize];
                matches!(r.kind, ENodeKind::Op)
                    && r.dialect == DIALECT_TREE
                    && r.op == OP_TREE_APP
                    && r.orig_children.len() == 2
            })
            .collect();
        for f2_nid in f2_nids {
            let f1_c = self.find_mut(self.enodes[f2_nid as usize].orig_children[0]);
            let y_nid = self.enodes[f2_nid as usize].orig_children[1];
            let f1_nids: Vec<ENodeId> = self.classes[&f1_c]
                .nodes
                .iter()
                .copied()
                .filter(|&id| {
                    let r = &self.enodes[id as usize];
                    matches!(r.kind, ENodeKind::Op)
                        && r.dialect == DIALECT_TREE
                        && r.op == OP_TREE_APP
                        && r.orig_children.len() == 2
                })
                .collect();
            for f1_nid in f1_nids {
                let leaf_c = self.find_mut(self.enodes[f1_nid as usize].orig_children[0]);
                let a_c = self.find_mut(self.enodes[f1_nid as usize].orig_children[1]);
                let Some(leaf_nid) = self.classes[&leaf_c]
                    .nodes
                    .iter()
                    .copied()
                    .find(|&id| self.is_tree_leaf_enode(id))
                else {
                    continue;
                };
                let a_nids: Vec<ENodeId> = self.classes[&a_c].nodes.clone();
                for a_nid in a_nids {
                    if self.is_tree_leaf_enode(a_nid) {
                        // Rule 1: ((Δ Δ) y) z -> y
                        let tf1 = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[leaf_nid, a_nid]);
                        let tf2 = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf1, y_nid]);
                        let lhs_nid = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf2, z_nid]);
                        if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                            && self.union_with_justif(
                                lhs_nid,
                                y_nid,
                                EdgeJustif::Tree {
                                    lhs_nid,
                                    rhs_nid: y_nid,
                                },
                            )
                        {
                            merges += 1;
                        }
                    } else if matches!(self.enodes[a_nid as usize].kind, ENodeKind::Op)
                        && self.enodes[a_nid as usize].dialect == DIALECT_TREE
                        && self.enodes[a_nid as usize].op == OP_TREE_APP
                        && self.enodes[a_nid as usize].orig_children.len() == 2
                    {
                        let al_c = self.find_mut(self.enodes[a_nid as usize].orig_children[0]);
                        let x_nid = self.enodes[a_nid as usize].orig_children[1];
                        if let Some(al_leaf) = self.classes[&al_c]
                            .nodes
                            .iter()
                            .copied()
                            .find(|&id| self.is_tree_leaf_enode(id))
                        {
                            // Rule 2: ((Δ (Δ x)) y) z -> (y z) (x z)
                            let exact_a =
                                self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[al_leaf, x_nid]);
                            let tf1 = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[leaf_nid, exact_a]);
                            let tf2 = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf1, y_nid]);
                            let lhs_nid = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf2, z_nid]);
                            let yz = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[y_nid, z_nid]);
                            let xz = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[x_nid, z_nid]);
                            let rhs_nid = self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[yz, xz]);
                            if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                                && self.union_with_justif(
                                    lhs_nid,
                                    rhs_nid,
                                    EdgeJustif::Tree { lhs_nid, rhs_nid },
                                )
                            {
                                merges += 1;
                            }
                        } else {
                            // Rule 3: ((Δ ((Δ w) x)) y) z -> (z w) x
                            let al_nids: Vec<ENodeId> = self.classes[&al_c]
                                .nodes
                                .iter()
                                .copied()
                                .filter(|&id| {
                                    let r = &self.enodes[id as usize];
                                    matches!(r.kind, ENodeKind::Op)
                                        && r.dialect == DIALECT_TREE
                                        && r.op == OP_TREE_APP
                                        && r.orig_children.len() == 2
                                })
                                .collect();
                            for al_nid in al_nids {
                                let all_c =
                                    self.find_mut(self.enodes[al_nid as usize].orig_children[0]);
                                let w_nid = self.enodes[al_nid as usize].orig_children[1];
                                if let Some(all_leaf) = self.classes[&all_c]
                                    .nodes
                                    .iter()
                                    .copied()
                                    .find(|&id| self.is_tree_leaf_enode(id))
                                {
                                    let exact_al = self.add_op(
                                        DIALECT_TREE,
                                        OP_TREE_APP,
                                        0,
                                        &[all_leaf, w_nid],
                                    );
                                    let exact_a = self.add_op(
                                        DIALECT_TREE,
                                        OP_TREE_APP,
                                        0,
                                        &[exact_al, x_nid],
                                    );
                                    let tf1 = self.add_op(
                                        DIALECT_TREE,
                                        OP_TREE_APP,
                                        0,
                                        &[leaf_nid, exact_a],
                                    );
                                    let tf2 =
                                        self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf1, y_nid]);
                                    let lhs_nid =
                                        self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[tf2, z_nid]);
                                    let zw = self.add_op(
                                        DIALECT_TREE,
                                        OP_TREE_APP,
                                        0,
                                        &[z_nid, w_nid],
                                    );
                                    let rhs_nid =
                                        self.add_op(DIALECT_TREE, OP_TREE_APP, 0, &[zw, x_nid]);
                                    if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                                        && self.union_with_justif(
                                            lhs_nid,
                                            rhs_nid,
                                            EdgeJustif::Tree { lhs_nid, rhs_nid },
                                        )
                                    {
                                        merges += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        merges
    }

    fn is_triage_leaf_enode(&self, nid: ENodeId) -> bool {
        let r = &self.enodes[nid as usize];
        matches!(r.kind, ENodeKind::Op)
            && r.dialect == DIALECT_TRIAGE
            && r.op == OP_TRIAGE_LEAF
            && r.bind_mask == 0
            && r.orig_children.is_empty()
    }

    fn try_triage_reduce_enode(&mut self, z_app_nid: ENodeId) -> usize {
        let mut merges = 0usize;
        let f2_c = self.find_mut(self.enodes[z_app_nid as usize].orig_children[0]);
        let z_orig = self.enodes[z_app_nid as usize].orig_children[1];
        let z_c = self.find_mut(z_orig);
        let f2_nids: Vec<ENodeId> = self.classes[&f2_c]
            .nodes
            .iter()
            .copied()
            .filter(|&id| {
                let r = &self.enodes[id as usize];
                matches!(r.kind, ENodeKind::Op)
                    && r.dialect == DIALECT_TRIAGE
                    && r.op == OP_TRIAGE_APP
                    && r.bind_mask == 0
                    && r.orig_children.len() == 2
            })
            .collect();
        for f2_nid in f2_nids {
            let f1_c = self.find_mut(self.enodes[f2_nid as usize].orig_children[0]);
            let y_nid = self.enodes[f2_nid as usize].orig_children[1];
            let f1_nids: Vec<ENodeId> = self.classes[&f1_c]
                .nodes
                .iter()
                .copied()
                .filter(|&id| {
                    let r = &self.enodes[id as usize];
                    matches!(r.kind, ENodeKind::Op)
                        && r.dialect == DIALECT_TRIAGE
                        && r.op == OP_TRIAGE_APP
                        && r.bind_mask == 0
                        && r.orig_children.len() == 2
                })
                .collect();
            for f1_nid in f1_nids {
                let leaf_c = self.find_mut(self.enodes[f1_nid as usize].orig_children[0]);
                let a_c = self.find_mut(self.enodes[f1_nid as usize].orig_children[1]);
                let Some(leaf_nid) = self.classes[&leaf_c]
                    .nodes
                    .iter()
                    .copied()
                    .find(|&id| self.is_triage_leaf_enode(id))
                else {
                    continue;
                };
                let a_nids: Vec<ENodeId> = self.classes[&a_c].nodes.clone();
                for a_nid in a_nids {
                    if self.is_triage_leaf_enode(a_nid) {
                        // Rule 1: ((▽ ▽) y) z -> y
                        let tf1 = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[leaf_nid, a_nid]);
                        let tf2 = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf1, y_nid]);
                        let lhs_nid = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf2, z_orig]);
                        if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                            && self.union_with_justif(
                                lhs_nid,
                                y_nid,
                                EdgeJustif::Triage {
                                    lhs_nid,
                                    rhs_nid: y_nid,
                                },
                            )
                        {
                            merges += 1;
                        }
                    } else if matches!(self.enodes[a_nid as usize].kind, ENodeKind::Op)
                        && self.enodes[a_nid as usize].dialect == DIALECT_TRIAGE
                        && self.enodes[a_nid as usize].op == OP_TRIAGE_APP
                        && self.enodes[a_nid as usize].orig_children.len() == 2
                    {
                        let al_c = self.find_mut(self.enodes[a_nid as usize].orig_children[0]);
                        let x_nid = self.enodes[a_nid as usize].orig_children[1];
                        if let Some(al_leaf) = self.classes[&al_c]
                            .nodes
                            .iter()
                            .copied()
                            .find(|&id| self.is_triage_leaf_enode(id))
                        {
                            // Rule 2: ((▽ (▽ x)) y) z -> (y z) (x z)
                            let exact_a =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[al_leaf, x_nid]);
                            let tf1 =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[leaf_nid, exact_a]);
                            let tf2 = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf1, y_nid]);
                            let lhs_nid =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf2, z_orig]);
                            let yz = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[y_nid, z_orig]);
                            let xz = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[x_nid, z_orig]);
                            let rhs_nid = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[yz, xz]);
                            if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                                && self.union_with_justif(
                                    lhs_nid,
                                    rhs_nid,
                                    EdgeJustif::Triage { lhs_nid, rhs_nid },
                                )
                            {
                                merges += 1;
                            }
                        } else {
                            // Rules 3a-3c: ((▽ ((▽ w) x)) y) z
                            let al_nids: Vec<ENodeId> = self.classes[&al_c]
                                .nodes
                                .iter()
                                .copied()
                                .filter(|&id| {
                                    let r = &self.enodes[id as usize];
                                    matches!(r.kind, ENodeKind::Op)
                                        && r.dialect == DIALECT_TRIAGE
                                        && r.op == OP_TRIAGE_APP
                                        && r.orig_children.len() == 2
                                })
                                .collect();
                            let z_nids: Vec<ENodeId> = self.classes[&z_c].nodes.clone();
                            for al_nid in al_nids {
                                let all_c =
                                    self.find_mut(self.enodes[al_nid as usize].orig_children[0]);
                                let w_nid = self.enodes[al_nid as usize].orig_children[1];
                                let Some(all_leaf) = self.classes[&all_c]
                                    .nodes
                                    .iter()
                                    .copied()
                                    .find(|&id| self.is_triage_leaf_enode(id))
                                else {
                                    continue;
                                };
                                let exact_al = self.add_op(
                                    DIALECT_TRIAGE,
                                    OP_TRIAGE_APP,
                                    0,
                                    &[all_leaf, w_nid],
                                );
                                let exact_a = self.add_op(
                                    DIALECT_TRIAGE,
                                    OP_TRIAGE_APP,
                                    0,
                                    &[exact_al, x_nid],
                                );
                                let tf1 = self.add_op(
                                    DIALECT_TRIAGE,
                                    OP_TRIAGE_APP,
                                    0,
                                    &[leaf_nid, exact_a],
                                );
                                let tf2 =
                                    self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf1, y_nid]);

                                for &zn in &z_nids {
                                    if self.is_triage_leaf_enode(zn) {
                                        // Rule 3a: ... ▽ -> w
                                        let lhs_nid = self.add_op(
                                            DIALECT_TRIAGE,
                                            OP_TRIAGE_APP,
                                            0,
                                            &[tf2, zn],
                                        );
                                        if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                                            && self.union_with_justif(
                                                lhs_nid,
                                                w_nid,
                                                EdgeJustif::Triage {
                                                    lhs_nid,
                                                    rhs_nid: w_nid,
                                                },
                                            )
                                        {
                                            merges += 1;
                                        }
                                    } else if matches!(self.enodes[zn as usize].kind, ENodeKind::Op)
                                        && self.enodes[zn as usize].dialect == DIALECT_TRIAGE
                                        && self.enodes[zn as usize].op == OP_TRIAGE_APP
                                        && self.enodes[zn as usize].orig_children.len() == 2
                                    {
                                        let zl_c = self.find_mut(
                                            self.enodes[zn as usize].orig_children[0],
                                        );
                                        let z_arg = self.enodes[zn as usize].orig_children[1];
                                        if let Some(zl_leaf) = self.classes[&zl_c]
                                            .nodes
                                            .iter()
                                            .copied()
                                            .find(|&id| self.is_triage_leaf_enode(id))
                                        {
                                            // Rule 3b: ... (▽ u) -> x u
                                            let exact_z = self.add_op(
                                                DIALECT_TRIAGE,
                                                OP_TRIAGE_APP,
                                                0,
                                                &[zl_leaf, z_arg],
                                            );
                                            let lhs_nid = self.add_op(
                                                DIALECT_TRIAGE,
                                                OP_TRIAGE_APP,
                                                0,
                                                &[tf2, exact_z],
                                            );
                                            let rhs_nid = self.add_op(
                                                DIALECT_TRIAGE,
                                                OP_TRIAGE_APP,
                                                0,
                                                &[x_nid, z_arg],
                                            );
                                            if self.find_mut(lhs_nid) == self.find_mut(z_app_nid)
                                                && self.union_with_justif(
                                                    lhs_nid,
                                                    rhs_nid,
                                                    EdgeJustif::Triage { lhs_nid, rhs_nid },
                                                )
                                            {
                                                merges += 1;
                                            }
                                        } else {
                                            // Rule 3c: ... ((▽ u) v) -> (y u) v
                                            let zl_nids: Vec<ENodeId> = self.classes[&zl_c]
                                                .nodes
                                                .iter()
                                                .copied()
                                                .filter(|&id| {
                                                    let r = &self.enodes[id as usize];
                                                    matches!(r.kind, ENodeKind::Op)
                                                        && r.dialect == DIALECT_TRIAGE
                                                        && r.op == OP_TRIAGE_APP
                                                        && r.orig_children.len() == 2
                                                })
                                                .collect();
                                            for zl_nid in zl_nids {
                                                let zll_c = self.find_mut(
                                                    self.enodes[zl_nid as usize].orig_children[0],
                                                );
                                                let u_nid =
                                                    self.enodes[zl_nid as usize].orig_children[1];
                                                let Some(zll_leaf) = self.classes[&zll_c]
                                                    .nodes
                                                    .iter()
                                                    .copied()
                                                    .find(|&id| self.is_triage_leaf_enode(id))
                                                else {
                                                    continue;
                                                };
                                                let exact_zl = self.add_op(
                                                    DIALECT_TRIAGE,
                                                    OP_TRIAGE_APP,
                                                    0,
                                                    &[zll_leaf, u_nid],
                                                );
                                                let exact_z = self.add_op(
                                                    DIALECT_TRIAGE,
                                                    OP_TRIAGE_APP,
                                                    0,
                                                    &[exact_zl, z_arg],
                                                );
                                                let lhs_nid = self.add_op(
                                                    DIALECT_TRIAGE,
                                                    OP_TRIAGE_APP,
                                                    0,
                                                    &[tf2, exact_z],
                                                );
                                                let yu = self.add_op(
                                                    DIALECT_TRIAGE,
                                                    OP_TRIAGE_APP,
                                                    0,
                                                    &[y_nid, u_nid],
                                                );
                                                let rhs_nid = self.add_op(
                                                    DIALECT_TRIAGE,
                                                    OP_TRIAGE_APP,
                                                    0,
                                                    &[yu, z_arg],
                                                );
                                                if self.find_mut(lhs_nid)
                                                    == self.find_mut(z_app_nid)
                                                    && self.union_with_justif(
                                                        lhs_nid,
                                                        rhs_nid,
                                                        EdgeJustif::Triage { lhs_nid, rhs_nid },
                                                    )
                                                {
                                                    merges += 1;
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
        }
        merges
    }
    /// `(best_nid, best_term_id)` (breaking cycles cleanly via fixed-point cost DP).
    pub fn extract_best(&mut self, class_id: EClassId) -> (ENodeId, u32) {
        let mut best_cost: HashMap<EClassId, (usize, ENodeId)> = HashMap::new();
        loop {
            let mut changed = false;
            for (&cid, cd) in &self.classes {
                for &nid in &cd.nodes {
                    let rec = &self.enodes[nid as usize];
                    let cost = match rec.kind {
                        ENodeKind::ConstI64(_) | ENodeKind::ConstSym(_) | ENodeKind::BVar(_) => {
                            Some(1usize)
                        }
                        ENodeKind::Op => {
                            let mut sum = 1usize;
                            let mut ok = true;
                            for &child_nid in &rec.orig_children {
                                let cc = self.find(child_nid);
                                if let Some(&(ccost, _)) = best_cost.get(&cc) {
                                    sum = sum.saturating_add(ccost);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok { Some(sum) } else { None }
                        }
                    };
                    if let Some(c) = cost {
                        let replace = match best_cost.get(&cid) {
                            None => true,
                            Some(&(old_c, _)) => c < old_c,
                        };
                        if replace {
                            best_cost.insert(cid, (c, nid));
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let root_c = self.find_mut(class_id);
        let best_nid = self.build_extracted_node(root_c, &best_cost);
        let tid = self.enodes[best_nid as usize].term_id;
        (best_nid, tid)
    }

    fn build_extracted_node(
        &mut self,
        class_id: EClassId,
        best_cost: &HashMap<EClassId, (usize, ENodeId)>,
    ) -> ENodeId {
        let rc = self.find_mut(class_id);
        let (_, chosen_nid) = best_cost[&rc];
        let rec = self.enodes[chosen_nid as usize].clone();
        match rec.kind {
            ENodeKind::ConstI64(_) | ENodeKind::ConstSym(_) | ENodeKind::BVar(_) => chosen_nid,
            ENodeKind::Op => {
                let mut new_children = Vec::with_capacity(rec.orig_children.len());
                for &cnid in &rec.orig_children {
                    new_children.push(self.build_extracted_node(cnid, best_cost));
                }
                self.add_op(rec.dialect, rec.op, rec.bind_mask, &new_children)
            }
        }
    }

    /// Reconstructs a concrete `ProofPool` derivation proving `enodes[src_nid].term_id ≡ enodes[dst_nid].term_id`.
    pub fn explain(&self, src_nid: ENodeId, dst_nid: ENodeId, pb: &mut ProofBuilder) -> u32 {
        self.explain_bounded(src_nid, dst_nid, u64::MAX, pb)
    }

    fn explain_bounded(
        &self,
        src_nid: ENodeId,
        dst_nid: ENodeId,
        max_seq: u64,
        pb: &mut ProofBuilder,
    ) -> u32 {
        if src_nid == dst_nid {
            return pb.refl(self.enodes[src_nid as usize].term_id);
        }
        // BFS in the acyclic proof tree using only edges with `seq <= max_seq`.
        let mut parent: HashMap<ENodeId, (ENodeId, ProofEdge)> = HashMap::new();
        let mut q = VecDeque::new();
        parent.insert(
            src_nid,
            (
                src_nid,
                ProofEdge {
                    to: src_nid,
                    seq: 0,
                    justif: EdgeJustif::Beta {
                        lhs_nid: src_nid,
                        rhs_nid: src_nid,
                    },
                },
            ),
        );
        q.push_back(src_nid);
        let mut found = false;
        while let Some(u) = q.pop_front() {
            if u == dst_nid {
                found = true;
                break;
            }
            for edge in &self.adj[u as usize] {
                if edge.seq <= max_seq && !parent.contains_key(&edge.to) {
                    parent.insert(edge.to, (u, edge.clone()));
                    q.push_back(edge.to);
                }
            }
        }
        assert!(found, "explain: nodes {} and {} are not in the same e-class", src_nid, dst_nid);

        let mut path = Vec::new();
        let mut cur = dst_nid;
        while cur != src_nid {
            let (prev, edge) = parent[&cur].clone();
            path.push((prev, cur, edge));
            cur = prev;
        }
        path.reverse();

        let mut acc: Option<u32> = None;
        for (u, v, edge) in path {
            let step_p = match edge.justif {
                EdgeJustif::Axiom {
                    rule_id,
                    lhs_nid,
                    rhs_nid,
                    env_nids,
                } => {
                    let env_tids: Vec<(u32, u32)> = env_nids
                        .iter()
                        .map(|&(m, enid)| (m, self.enodes[enid as usize].term_id))
                        .collect();
                    let p = pb.axiom_inst(
                        rule_id,
                        &env_tids,
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::Beta { lhs_nid, rhs_nid } => {
                    let p = pb.beta_reduce(
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::ConstFold { lhs_nid, rhs_nid } => {
                    let p = pb.const_fold(
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::Tree { lhs_nid, rhs_nid } => {
                    let p = pb.tree_reduce(
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::Cap { lhs_nid, rhs_nid } => {
                    let p = pb.cap_reduce(
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::Triage { lhs_nid, rhs_nid } => {
                    let p = pb.triage_reduce(
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
                EdgeJustif::Cong {
                    lhs_nid,
                    rhs_nid,
                    child_pairs,
                } => {
                    let sub_steps: Vec<u32> = child_pairs
                        .iter()
                        .map(|&(c1, c2)| self.explain_bounded(c1, c2, edge.seq - 1, pb))
                        .collect();
                    let rec = &self.enodes[lhs_nid as usize];
                    let p = pb.cong(
                        rec.dialect,
                        rec.op,
                        rec.bind_mask,
                        &sub_steps,
                        self.enodes[lhs_nid as usize].term_id,
                        self.enodes[rhs_nid as usize].term_id,
                    );
                    if u == lhs_nid && v == rhs_nid {
                        p
                    } else {
                        pb.symm(p)
                    }
                }
            };
            acc = Some(match acc {
                None => step_p,
                Some(prev_p) => pb.trans(prev_p, step_p),
            });
        }
        acc.unwrap()
    }

    /// Saturates, extracts the minimum-cost equivalent term, generates a `ProofPool`,
    /// AND verifies it through the Verus-verified `verify_proof` kernel!
    pub fn simplify_and_verify(
        &mut self,
        rules: &RuleBook,
        root_nid: ENodeId,
        max_iters: usize,
    ) -> Result<(u32, ProofPool, u32), ProofError> {
        self.saturate(rules, max_iters);
        let (best_nid, best_tid) = self.extract_best(root_nid);
        let mut pb = ProofBuilder::new();
        let proof_root = self.explain(root_nid, best_nid, &mut pb);
        let proofs = pb.into_pool();
        let (pl, pr) = verify_proof(rules, &self.pool, &proofs, proof_root)?;
        debug_assert_eq!(pl, self.enodes[root_nid as usize].term_id);
        debug_assert_eq!(pr, best_tid);
        Ok((best_tid, proofs, proof_root))
    }

    /// Saturates up to `max_iters` and, if `a_nid` and `b_nid` become equivalent, returns a
    /// Verus-verified `(ProofPool, proof_step_id)` proving `a ≡ b`.
    pub fn prove_equiv(
        &mut self,
        rules: &RuleBook,
        a_nid: ENodeId,
        b_nid: ENodeId,
        max_iters: usize,
    ) -> Result<Option<(ProofPool, u32)>, ProofError> {
        self.saturate(rules, max_iters);
        if self.find_mut(a_nid) != self.find_mut(b_nid) {
            return Ok(None);
        }
        let mut pb = ProofBuilder::new();
        let proof_root = self.explain(a_nid, b_nid, &mut pb);
        let proofs = pb.into_pool();
        let (pl, pr) = verify_proof(rules, &self.pool, &proofs, proof_root)?;
        debug_assert_eq!(pl, self.enodes[a_nid as usize].term_id);
        debug_assert_eq!(pr, self.enodes[b_nid as usize].term_id);
        Ok(Some((proofs, proof_root)))
    }

    // ========================================================================
    // `slate` Relational E-Matching & WCOJ Integration
    // ========================================================================

    /// Materializes this e-graph's canonicalized e-nodes into a `slate::SlateDb`
    /// so any pattern (including cyclic multi-joins) can be e-matched via `slate::wcoj`.
    pub fn materialize_slate_db(&self) -> Result<SlateDb<slate::MemStorage>, slate::SlateError> {
        let mut db = SlateDb::open_in_memory()?;
        db.define_attr(":eg/nid", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/class", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/op-tag", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/bind-mask", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/arity", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/c0", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/c1", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/c2", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/i64", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/sym", AttrSchema::new(ValueType::Int));
        db.define_attr(":eg/bvar", AttrSchema::new(ValueType::Int));

        let mut tx = TxBuilder::new();
        for (idx, rec) in self.enodes.iter().enumerate() {
            let tmp = -((idx as i64) + 1);
            let cls = self.find(rec.id) as i64;
            tx.push_assert(EntityArg::Temp(tmp), ":eg/nid", TxVal::Int(rec.id as i64));
            tx.push_assert(EntityArg::Temp(tmp), ":eg/class", TxVal::Int(cls));
            match rec.kind {
                ENodeKind::ConstI64(v) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/i64", TxVal::Int(v));
                }
                ENodeKind::ConstSym(s) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/sym", TxVal::Int(s as i64));
                }
                ENodeKind::BVar(b) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/bvar", TxVal::Int(b as i64));
                }
                ENodeKind::Op => {
                    let tag = ((rec.dialect as i64) << 32) | (rec.op as i64);
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/op-tag", TxVal::Int(tag));
                    tx.push_assert(
                        EntityArg::Temp(tmp),
                        ":eg/bind-mask",
                        TxVal::Int(rec.bind_mask as i64),
                    );
                    tx.push_assert(
                        EntityArg::Temp(tmp),
                        ":eg/arity",
                        TxVal::Int(rec.orig_children.len() as i64),
                    );
                    for (ci, &cnid) in rec.orig_children.iter().enumerate() {
                        let c_attr = match ci {
                            0 => ":eg/c0",
                            1 => ":eg/c1",
                            2 => ":eg/c2",
                            _ => continue,
                        };
                        tx.push_assert(
                            EntityArg::Temp(tmp),
                            c_attr,
                            TxVal::Int(self.find(cnid) as i64),
                        );
                    }
                }
            }
        }
        db.transact(tx)?;
        Ok(db)
    }

    /// Compiles a `TermPool` pattern `pat_pool[pat_id]` into a `slate::Query` (which executes
    /// via `slate`'s query planner + `wcoj` Leapfrog Triejoin on cyclic joins!), returning
    /// `(matched_root_class, meta_bindings_as_eclasses)`.
    pub fn ematch_via_slate_query(
        &self,
        pat_pool: &TermPool,
        pat_id: u32,
    ) -> Result<Vec<(EClassId, HashMap<u32, EClassId>)>, slate::SlateError> {
        let db = self.materialize_slate_db()?;
        let mut next_var: u16 = 1;
        let mut meta_vars: HashMap<u32, Var> = HashMap::new();
        let mut clauses: Vec<WhereClause> = Vec::new();
        let root_cls_var = Var(0);

        fn compile_pat(
            pat_pool: &TermPool,
            pid: u32,
            cls_var: Var,
            next_var: &mut u16,
            meta_vars: &mut HashMap<u32, Var>,
            clauses: &mut Vec<WhereClause>,
        ) {
            let alloc_var = |nv: &mut u16| {
                let v = Var(*nv);
                *nv += 1;
                v
            };
            match pat_pool.nodes[pid as usize] {
                TermNode::Meta { id: mid } => {
                    if let Some(&mv) = meta_vars.get(&mid) {
                        // Force equality with shared metavariable by reusing `mv` via auxiliary node
                        let en_v = alloc_var(next_var);
                        clauses.push(WhereClause::Pattern {
                            e: SlateTerm::Var(en_v),
                            a: ":eg/class".into(),
                            v: SlateTerm::Var(cls_var),
                        });
                        clauses.push(WhereClause::Pattern {
                            e: SlateTerm::Var(en_v),
                            a: ":eg/class".into(),
                            v: SlateTerm::Var(mv),
                        });
                    } else {
                        meta_vars.insert(mid, cls_var);
                        let en_v = alloc_var(next_var);
                        clauses.push(WhereClause::Pattern {
                            e: SlateTerm::Var(en_v),
                            a: ":eg/class".into(),
                            v: SlateTerm::Var(cls_var),
                        });
                    }
                }
                TermNode::ConstI64 { val } => {
                    let en_v = alloc_var(next_var);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/i64".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(val)),
                    });
                }
                TermNode::ConstSym { sym } => {
                    let en_v = alloc_var(next_var);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/sym".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(sym as i64)),
                    });
                }
                TermNode::BVar { idx } => {
                    let en_v = alloc_var(next_var);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/bvar".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(idx as i64)),
                    });
                }
                TermNode::Op {
                    dialect,
                    op,
                    bind_mask,
                    args_start,
                    args_len,
                } => {
                    let en_v = alloc_var(next_var);
                    let tag = ((dialect as i64) << 32) | (op as i64);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/op-tag".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(tag)),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/bind-mask".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(bind_mask as i64)),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/arity".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(args_len as i64)),
                    });
                    for k in 0..(args_len as usize) {
                        let pat_c = pat_pool.args[(args_start as usize) + k];
                        let child_cls_v = if let TermNode::Meta { id: mid } =
                            pat_pool.nodes[pat_c as usize]
                        {
                            if let Some(&existing_mv) = meta_vars.get(&mid) {
                                existing_mv
                            } else {
                                let nv = alloc_var(next_var);
                                meta_vars.insert(mid, nv);
                                nv
                            }
                        } else {
                            alloc_var(next_var)
                        };
                        let attr_name = match k {
                            0 => ":eg/c0",
                            1 => ":eg/c1",
                            2 => ":eg/c2",
                            _ => panic!("slate relational e-matching supports arity <= 3"),
                        };
                        clauses.push(WhereClause::Pattern {
                            e: SlateTerm::Var(en_v),
                            a: attr_name.into(),
                            v: SlateTerm::Var(child_cls_v),
                        });
                        if !matches!(pat_pool.nodes[pat_c as usize], TermNode::Meta { .. }) {
                            compile_pat(pat_pool, pat_c, child_cls_v, next_var, meta_vars, clauses);
                        }
                    }
                }
            }
        }

        compile_pat(
            pat_pool,
            pat_id,
            root_cls_var,
            &mut next_var,
            &mut meta_vars,
            &mut clauses,
        );

        let mut meta_list: Vec<(u32, Var)> = meta_vars.into_iter().collect();
        meta_list.sort_by_key(|&(m, _)| m);

        let mut find_exprs = vec![FindExpr::Var(root_cls_var)];
        for &(_, mv) in &meta_list {
            find_exprs.push(FindExpr::Var(mv));
        }

        let mut query = Query::find_rel(find_exprs);
        query.where_clauses = clauses;
        let (out_store, rel_ref) = db.query(&query, &[])?;
        let n_rows = out_store.vec_len(rel_ref).unwrap_or(0);
        let mut matches = Vec::with_capacity(n_rows as usize);
        for row_idx in 0..n_rows {
            let row_ref = out_store.vec_get(rel_ref, row_idx).unwrap();
            let cls_ref = out_store.vec_get(row_ref, 0).unwrap();
            let cls_val = out_store.read_i64(cls_ref).unwrap() as EClassId;
            let mut env = HashMap::new();
            for (mi, &(mid, _)) in meta_list.iter().enumerate() {
                let m_ref = out_store.vec_get(row_ref, (1 + mi) as u64).unwrap();
                let m_cls = out_store.read_i64(m_ref).unwrap() as EClassId;
                env.insert(mid, m_cls);
            }
            matches.push((cls_val, env));
        }
        Ok(matches)
    }
}
