use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasherDefault, Hash, Hasher};

use slate::{
    AttrSchema, EntityArg, FindExpr, Query, SlateDb, Term as SlateTerm, TxBuilder, TxVal, Var,
    WhereClause, ValueType,
};

#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        const K: u64 = 0x517cc1b727220a95;
        while bytes.len() >= 8 {
            let chunk = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            self.0 = (self.0.rotate_left(5) ^ chunk).wrapping_mul(K);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let chunk = u32::from_ne_bytes(bytes[..4].try_into().unwrap()) as u64;
            self.0 = (self.0.rotate_left(5) ^ chunk).wrapping_mul(K);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ (b as u64)).wrapping_mul(K);
        }
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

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
    Ref([u8; 32]),
    CycleRef(u32),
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
    Ref([u8; 32]),
    CycleRef(u32),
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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SmallChildren {
    Inline { len: u8, buf: [u32; 5] },
    Heap(Vec<u32>),
}

impl SmallChildren {
    #[inline]
    fn from_slice(slice: &[u32]) -> Self {
        if slice.len() <= 5 {
            let mut buf = [0u32; 5];
            buf[..slice.len()].copy_from_slice(slice);
            SmallChildren::Inline {
                len: slice.len() as u8,
                buf,
            }
        } else {
            SmallChildren::Heap(slice.to_vec())
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum FastKey {
    ConstI64(i64),
    ConstSym(u32),
    BVar(u32),
    Ref([u8; 32]),
    CycleRef(u32),
    Op {
        dialect: u32,
        op: u32,
        bind_mask: u32,
        children: SmallChildren,
    },
}

#[derive(Clone, Debug)]
enum SmallEnv {
    Inline {
        len: u8,
        entries: [(u32, ENodeId); 16],
    },
    Heap(Vec<(u32, ENodeId)>),
}

impl SmallEnv {
    #[inline]
    fn new() -> Self {
        SmallEnv::Inline {
            len: 0,
            entries: [(0, 0); 16],
        }
    }

    #[inline]
    fn get(&self, mid: u32) -> Option<ENodeId> {
        match self {
            SmallEnv::Inline { len, entries } => {
                for &(k, v) in &entries[..(*len as usize)] {
                    if k == mid {
                        return Some(v);
                    }
                }
                None
            }
            SmallEnv::Heap(vec) => {
                for &(k, v) in vec {
                    if k == mid {
                        return Some(v);
                    }
                }
                None
            }
        }
    }

    #[inline]
    fn insert(&mut self, mid: u32, nid: ENodeId) {
        match self {
            SmallEnv::Inline { len, entries } => {
                let n = *len as usize;
                for i in 0..n {
                    if entries[i].0 == mid {
                        entries[i].1 = nid;
                        return;
                    }
                }
                if n < 16 {
                    entries[n] = (mid, nid);
                    *len += 1;
                } else {
                    let mut v = entries.to_vec();
                    v.push((mid, nid));
                    *self = SmallEnv::Heap(v);
                }
            }
            SmallEnv::Heap(vec) => {
                for entry in vec.iter_mut() {
                    if entry.0 == mid {
                        entry.1 = nid;
                        return;
                    }
                }
                vec.push((mid, nid));
            }
        }
    }

    #[inline]
    fn iter(&self) -> impl Iterator<Item = (u32, ENodeId)> + '_ {
        enum Iter<'a> {
            Slice(std::slice::Iter<'a, (u32, ENodeId)>),
        }
        impl<'a> Iterator for Iter<'a> {
            type Item = (u32, ENodeId);
            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                match self {
                    Iter::Slice(it) => it.next().copied(),
                }
            }
        }
        match self {
            SmallEnv::Inline { len, entries } => Iter::Slice(entries[..(*len as usize)].iter()),
            SmallEnv::Heap(vec) => Iter::Slice(vec.iter()),
        }
    }

    fn to_hashmap(&self) -> HashMap<u32, ENodeId> {
        let mut m = HashMap::new();
        for (k, v) in self.iter() {
            m.insert(k, v);
        }
        m
    }

    fn from_hashmap(m: &HashMap<u32, ENodeId>) -> Self {
        let mut out = Self::new();
        for (&k, &v) in m {
            out.insert(k, v);
        }
        out
    }
}

struct SlateEGraphCache {
    db: SlateDb<slate::MemStorage>,
    synced_enodes: usize,
    entity_eids: Vec<u64>,
    synced_classes: Vec<EClassId>,
    synced_children: Vec<Vec<EClassId>>,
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
    classes: Vec<EClassData>,
    class_best_rep: Vec<(u32, ENodeId)>,
    class_dirty_gen: Vec<u32>,
    rebuild_gen: u32,
    hashcons: FastMap<FastKey, ENodeId>,
    term_intern: FastMap<FastKey, u32>,
    op_enodes: FastMap<(u32, u32), Vec<ENodeId>>,
    pending_merges: Vec<(ENodeId, ENodeId)>,
    adj: Vec<Vec<ProofEdge>>,
    merge_seq: u64,
    slate_cache: Option<SlateEGraphCache>,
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
            classes: Vec::new(),
            class_best_rep: Vec::new(),
            class_dirty_gen: Vec::new(),
            rebuild_gen: 1,
            hashcons: FastMap::default(),
            term_intern: FastMap::default(),
            op_enodes: FastMap::default(),
            pending_merges: Vec::new(),
            adj: Vec::new(),
            merge_seq: 0,
            slate_cache: None,
        }
    }

    #[inline]
    pub fn find(&self, mut id: EClassId) -> EClassId {
        while self.uf_parent[id as usize] != id {
            id = self.uf_parent[id as usize];
        }
        id
    }

    #[inline]
    fn find_mut(&mut self, id: EClassId) -> EClassId {
        let mut root = id;
        while self.uf_parent[root as usize] != root {
            root = self.uf_parent[root as usize];
        }
        let mut cur = id;
        while self.uf_parent[cur as usize] != root {
            let next = self.uf_parent[cur as usize];
            self.uf_parent[cur as usize] = root;
            cur = next;
        }
        root
    }

    fn alloc_term_leaf(&mut self, key: FastKey, node: TermNode) -> u32 {
        if let Some(&tid) = self.term_intern.get(&key) {
            return tid;
        }
        let tid = self.pool.push_leaf(node).expect("TermPool leaf capacity exceeded");
        self.term_intern.insert(key, tid);
        tid
    }

    fn alloc_term_op(&mut self, dialect: u32, op: u32, bind_mask: u32, child_tids: &[u32]) -> u32 {
        let key = FastKey::Op {
            dialect,
            op,
            bind_mask,
            children: SmallChildren::from_slice(child_tids),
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

    fn canonical_key_for_record(&mut self, pnid: ENodeId) -> FastKey {
        let kind_tag = match self.enodes[pnid as usize].kind {
            ENodeKind::ConstI64(v) => return FastKey::ConstI64(v),
            ENodeKind::ConstSym(s) => return FastKey::ConstSym(s),
            ENodeKind::BVar(i) => return FastKey::BVar(i),
            ENodeKind::Ref(h) => return FastKey::Ref(h),
            ENodeKind::CycleRef(c) => return FastKey::CycleRef(c),
            ENodeKind::Op => (),
        };
        let _ = kind_tag;
        let n_ch = self.enodes[pnid as usize].orig_children.len();
        let dialect = self.enodes[pnid as usize].dialect;
        let op = self.enodes[pnid as usize].op;
        let bind_mask = self.enodes[pnid as usize].bind_mask;
        if n_ch <= 5 {
            let mut buf = [0u32; 5];
            for k in 0..n_ch {
                let cnid = self.enodes[pnid as usize].orig_children[k];
                buf[k] = self.find_mut(cnid);
            }
            FastKey::Op {
                dialect,
                op,
                bind_mask,
                children: SmallChildren::Inline {
                    len: n_ch as u8,
                    buf,
                },
            }
        } else {
            let orig = self.enodes[pnid as usize].orig_children.clone();
            let mut ch = Vec::with_capacity(orig.len());
            for cnid in orig {
                ch.push(self.find_mut(cnid));
            }
            FastKey::Op {
                dialect,
                op,
                bind_mask,
                children: SmallChildren::Heap(ch),
            }
        }
    }

    fn add_node_with_term(
        &mut self,
        key: FastKey,
        term_id: u32,
        dialect: u32,
        op: u32,
        bind_mask: u32,
        orig_children: Vec<ENodeId>,
        kind: ENodeKind,
    ) -> ENodeId {
        if let Some(&existing) = self.hashcons.get(&key) {
            if self.enodes[existing as usize].term_id == term_id {
                return existing;
            }
            let cls = self.find_mut(existing);
            for &cand in &self.classes[cls as usize].nodes {
                if self.enodes[cand as usize].term_id == term_id {
                    return cand;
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

        let mut cost = 1u32;
        let is_op = matches!(kind, ENodeKind::Op);
        if orig_children.len() <= 2 {
            let mut c0 = u32::MAX;
            for &cnid in &orig_children {
                let cc = self.find_mut(cnid);
                cost = cost.saturating_add(self.class_best_rep[cc as usize].0);
                if cc != c0 {
                    self.classes[cc as usize].parents.push(nid);
                    c0 = cc;
                }
            }
        } else {
            let mut seen: [EClassId; 8] = [u32::MAX; 8];
            let mut seen_len = 0usize;
            for &cnid in &orig_children {
                let cc = self.find_mut(cnid);
                cost = cost.saturating_add(self.class_best_rep[cc as usize].0);
                if seen_len < 8 {
                    if !seen[..seen_len].contains(&cc) {
                        seen[seen_len] = cc;
                        seen_len += 1;
                        self.classes[cc as usize].parents.push(nid);
                    }
                } else {
                    self.classes[cc as usize].parents.push(nid);
                }
            }
        }

        self.class_best_rep.push((cost, nid));
        self.class_dirty_gen.push(self.rebuild_gen);
        self.classes.push(EClassData {
            nodes: vec![nid],
            parents: Vec::new(),
        });
        if is_op {
            self.op_enodes.entry((dialect, op)).or_default().push(nid);
        }
        let rec = ENodeRecord {
            id: nid,
            term_id,
            dialect,
            op,
            bind_mask,
            orig_children,
            kind,
        };
        self.enodes.push(rec);
        nid
    }

    pub fn add_i64(&mut self, val: i64) -> ENodeId {
        let key = FastKey::ConstI64(val);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::ConstI64 { val });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::ConstI64(val))
    }

    pub fn add_sym(&mut self, sym: u32) -> ENodeId {
        let key = FastKey::ConstSym(sym);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::ConstSym { sym });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::ConstSym(sym))
    }

    pub fn add_bvar(&mut self, idx: u32) -> ENodeId {
        let key = FastKey::BVar(idx);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::BVar { idx });
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::BVar(idx))
    }

    pub fn add_ref(&mut self, hash: [u8; 32]) -> ENodeId {
        let key = FastKey::Ref(hash);
        let tid = if let Some(&t) = self.term_intern.get(&key) {
            t
        } else {
            let t = self.pool.push_ref(hash).expect("EGraph TermPool ref capacity");
            self.term_intern.insert(key.clone(), t);
            t
        };
        self.add_node_with_term(key, tid, 0, 0, 0, Vec::new(), ENodeKind::Ref(hash))
    }

    pub fn add_cycle_ref(&mut self, member_idx: u32) -> ENodeId {
        let key = FastKey::CycleRef(member_idx);
        let tid = self.alloc_term_leaf(key.clone(), TermNode::CycleRef { member_idx });
        self.add_node_with_term(
            key,
            tid,
            0,
            0,
            0,
            Vec::new(),
            ENodeKind::CycleRef(member_idx),
        )
    }

    pub fn add_op(&mut self, dialect: u32, op: u32, bind_mask: u32, children: &[ENodeId]) -> ENodeId {
        let n = children.len();
        if n <= 5 {
            let mut tid_buf = [0u32; 5];
            let mut cls_buf = [0u32; 5];
            for k in 0..n {
                let cnid = children[k];
                tid_buf[k] = self.enodes[cnid as usize].term_id;
                cls_buf[k] = self.find_mut(cnid);
            }
            let tid = self.alloc_term_op(dialect, op, bind_mask, &tid_buf[..n]);
            let key = FastKey::Op {
                dialect,
                op,
                bind_mask,
                children: SmallChildren::Inline {
                    len: n as u8,
                    buf: cls_buf,
                },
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
        } else {
            let child_tids: Vec<u32> = children
                .iter()
                .map(|&nid| self.enodes[nid as usize].term_id)
                .collect();
            let tid = self.alloc_term_op(dialect, op, bind_mask, &child_tids);
            let canon_children: Vec<EClassId> = children.iter().map(|&nid| self.find_mut(nid)).collect();
            let key = FastKey::Op {
                dialect,
                op,
                bind_mask,
                children: SmallChildren::Heap(canon_children),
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
    }

    /// Imports an arbitrary concrete AST from `src_pool[id]` into the e-graph, returning its `ENodeId`.
    pub fn add_term(&mut self, src_pool: &TermPool, id: u32) -> ENodeId {
        let mut memo = FastMap::default();
        self.add_term_rec(src_pool, id, &mut memo)
    }

    fn add_term_rec(
        &mut self,
        src_pool: &TermPool,
        id: u32,
        memo: &mut FastMap<u32, ENodeId>,
    ) -> ENodeId {
        if let Some(&nid) = memo.get(&id) {
            return nid;
        }
        let nid = match src_pool.nodes[id as usize] {
            TermNode::ConstI64 { val } => self.add_i64(val),
            TermNode::ConstSym { sym } => self.add_sym(sym),
            TermNode::BVar { idx } => self.add_bvar(idx),
            TermNode::Ref { hash_idx } => self.add_ref(src_pool.hashes[hash_idx as usize]),
            TermNode::CycleRef { member_idx } => self.add_cycle_ref(member_idx),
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

    fn add_internal_term(&mut self, id: u32) -> ENodeId {
        let mut memo = FastMap::default();
        self.add_internal_term_rec(id, &mut memo)
    }

    fn add_internal_term_rec(&mut self, id: u32, memo: &mut FastMap<u32, ENodeId>) -> ENodeId {
        if let Some(&nid) = memo.get(&id) {
            return nid;
        }
        let node = self.pool.nodes[id as usize];
        let nid = match node {
            TermNode::ConstI64 { val } => self.add_i64(val),
            TermNode::ConstSym { sym } => self.add_sym(sym),
            TermNode::BVar { idx } => self.add_bvar(idx),
            TermNode::Ref { hash_idx } => {
                let h = self.pool.hashes[hash_idx as usize];
                self.add_ref(h)
            }
            TermNode::CycleRef { member_idx } => self.add_cycle_ref(member_idx),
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
                    let cid = self.pool.args[(args_start as usize) + k];
                    children.push(self.add_internal_term_rec(cid, memo));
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
        let (keep, drop) =
            if self.classes[ra as usize].nodes.len() >= self.classes[rb as usize].nodes.len() {
                (ra, rb)
            } else {
                (rb, ra)
            };
        self.uf_parent[drop as usize] = keep;
        if self.class_best_rep[drop as usize].0 < self.class_best_rep[keep as usize].0 {
            self.class_best_rep[keep as usize] = self.class_best_rep[drop as usize];
        }
        let drop_nodes = std::mem::take(&mut self.classes[drop as usize].nodes);
        let drop_parents = std::mem::take(&mut self.classes[drop as usize].parents);
        self.classes[keep as usize].nodes.extend(drop_nodes);
        self.classes[keep as usize].parents.extend(drop_parents);
        self.pending_merges.push((a, b));
        true
    }

    /// Restores the congruence invariant after unions (`Cong` edges recorded cleanly).
    /// Also propagates `class_dirty_gen` upward along `parents` for incremental e-matching.
    /// Returns `true` if any congruence union occurred.
    pub fn rebuild(&mut self) -> bool {
        if self.pending_merges.is_empty() {
            return false;
        }
        self.rebuild_gen = self.rebuild_gen.wrapping_add(1).max(1);
        let stamp = self.rebuild_gen;
        let mut any_union = false;
        let mut work_classes = Vec::new();
        let mut dirty_q = VecDeque::new();

        while !self.pending_merges.is_empty() {
            let todo = std::mem::take(&mut self.pending_merges);
            work_classes.clear();
            for (a, _) in todo {
                let rc = self.find_mut(a);
                if self.class_dirty_gen[rc as usize] != stamp {
                    self.class_dirty_gen[rc as usize] = stamp;
                    work_classes.push(rc);
                    dirty_q.push_back(rc);
                }
            }
            let mut parent_nids = Vec::new();
            for &c in &work_classes {
                parent_nids.extend(self.classes[c as usize].parents.iter().copied());
            }
            for pnid in parent_nids {
                let key = self.canonical_key_for_record(pnid);
                if let Some(&existing) = self.hashcons.get(&key) {
                    if self.find_mut(existing) != self.find_mut(pnid) {
                        let pairs: Vec<(ENodeId, ENodeId)> = self.enodes[existing as usize]
                            .orig_children
                            .iter()
                            .copied()
                            .zip(self.enodes[pnid as usize].orig_children.iter().copied())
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
        // Upward transitive parent dirty propagation so nested patterns re-check affected ancestors.
        while let Some(c) = dirty_q.pop_front() {
            let rc = self.find_mut(c);
            let n_parents = self.classes[rc as usize].parents.len();
            for idx in 0..n_parents {
                let pnid = self.classes[rc as usize].parents[idx];
                let pc = self.find_mut(pnid);
                if self.class_dirty_gen[pc as usize] != stamp {
                    self.class_dirty_gen[pc as usize] = stamp;
                    dirty_q.push_back(pc);
                }
            }
        }
        any_union
    }

    /// Checks whether an `AxiomRule` is structural/AC/expansive (Stratum 1) vs directed/shrinking/lowering (Stratum 0).
    fn is_structural_or_ac_rule(pats: &TermPool, lhs: u32, rhs: u32) -> bool {
        fn pat_size(pats: &TermPool, id: u32) -> usize {
            match pats.nodes[id as usize] {
                TermNode::Op {
                    args_start,
                    args_len,
                    ..
                } => {
                    let mut s = 1usize;
                    for k in 0..(args_len as usize) {
                        s += pat_size(pats, pats.args[(args_start as usize) + k]);
                    }
                    s
                }
                _ => 1,
            }
        }
        fn collect_metas_inline(pats: &TermPool, id: u32, buf: &mut [u32; 16], len: &mut usize) -> bool {
            match pats.nodes[id as usize] {
                TermNode::Meta { id: mid } => {
                    if *len >= 16 {
                        return false;
                    }
                    buf[*len] = mid;
                    *len += 1;
                    true
                }
                TermNode::Op {
                    args_start,
                    args_len,
                    ..
                } => {
                    for k in 0..(args_len as usize) {
                        if !collect_metas_inline(
                            pats,
                            pats.args[(args_start as usize) + k],
                            buf,
                            len,
                        ) {
                            return false;
                        }
                    }
                    true
                }
                _ => true,
            }
        }
        let lsz = pat_size(pats, lhs);
        let rsz = pat_size(pats, rhs);
        if rsz > lsz {
            return true;
        }
        if rsz < lsz {
            return false;
        }
        // Same size: cross-dialect lowering (e.g. ssa_add -> arith_add) is directed (Stratum 0).
        let ld = match pats.nodes[lhs as usize] {
            TermNode::Op { dialect, .. } => Some(dialect),
            _ => None,
        };
        let rd = match pats.nodes[rhs as usize] {
            TermNode::Op { dialect, .. } => Some(dialect),
            _ => None,
        };
        if ld != rd {
            return false;
        }
        // Same size, same dialect, same multiset of metavariables (e.g. comm/assoc): Stratum 1!
        let mut lbuf = [0u32; 16];
        let mut rbuf = [0u32; 16];
        let mut llen = 0usize;
        let mut rlen = 0usize;
        if collect_metas_inline(pats, lhs, &mut lbuf, &mut llen)
            && collect_metas_inline(pats, rhs, &mut rbuf, &mut rlen)
        {
            if llen != rlen {
                return false;
            }
            lbuf[..llen].sort_unstable();
            rbuf[..rlen].sort_unstable();
            lbuf[..llen] == rbuf[..rlen]
        } else {
            true
        }
    }

    fn ematch_node_small(
        &self,
        pat_pool: &TermPool,
        pat_id: u32,
        nid: ENodeId,
        env: &SmallEnv,
        out: &mut Vec<(ENodeId, SmallEnv)>,
    ) {
        match pat_pool.nodes[pat_id as usize] {
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let rec = &self.enodes[nid as usize];
                if matches!(rec.kind, ENodeKind::Op)
                    && rec.dialect == dialect
                    && rec.op == op
                    && rec.bind_mask == bind_mask
                    && rec.orig_children.len() == args_len as usize
                {
                    self.ematch_children_small(
                        pat_pool,
                        args_start as usize,
                        args_len as usize,
                        0,
                        nid,
                        &rec.orig_children,
                        env,
                        out,
                    );
                }
            }
            _ => {
                let c = self.find(nid);
                self.ematch_class_small(pat_pool, pat_id, c, env, out);
            }
        }
    }

    fn ematch_children_small(
        &self,
        pat_pool: &TermPool,
        args_start: usize,
        args_len: usize,
        k: usize,
        root_nid: ENodeId,
        orig_children: &[ENodeId],
        env: &SmallEnv,
        out: &mut Vec<(ENodeId, SmallEnv)>,
    ) {
        if k == args_len {
            out.push((root_nid, env.clone()));
            return;
        }
        let pat_c = pat_pool.args[args_start + k];
        let child_c = self.find(orig_children[k]);
        match pat_pool.nodes[pat_c as usize] {
            TermNode::Meta { id: mid } => {
                if let Some(bound_nid) = env.get(mid) {
                    if self.find(bound_nid) == child_c {
                        self.ematch_children_small(
                            pat_pool,
                            args_start,
                            args_len,
                            k + 1,
                            root_nid,
                            orig_children,
                            env,
                            out,
                        );
                    }
                } else {
                    let rep = self.class_best_rep[child_c as usize].1;
                    let mut next_env = env.clone();
                    next_env.insert(mid, rep);
                    self.ematch_children_small(
                        pat_pool,
                        args_start,
                        args_len,
                        k + 1,
                        root_nid,
                        orig_children,
                        &next_env,
                        out,
                    );
                }
            }
            _ => {
                let mut sub = Vec::new();
                self.ematch_class_small(pat_pool, pat_c, child_c, env, &mut sub);
                for (_, next_env) in sub {
                    self.ematch_children_small(
                        pat_pool,
                        args_start,
                        args_len,
                        k + 1,
                        root_nid,
                        orig_children,
                        &next_env,
                        out,
                    );
                }
            }
        }
    }

    fn ematch_class_small(
        &self,
        pat_pool: &TermPool,
        pat_id: u32,
        class_id: EClassId,
        env: &SmallEnv,
        out: &mut Vec<(ENodeId, SmallEnv)>,
    ) {
        let root_c = self.find(class_id);
        match pat_pool.nodes[pat_id as usize] {
            TermNode::Meta { id: mid } => {
                if let Some(bound_nid) = env.get(mid) {
                    if self.find(bound_nid) == root_c {
                        out.push((bound_nid, env.clone()));
                    }
                } else {
                    let rep = self.class_best_rep[root_c as usize].1;
                    let mut next_env = env.clone();
                    next_env.insert(mid, rep);
                    out.push((rep, next_env));
                }
            }
            TermNode::ConstI64 { val } => {
                for &nid in &self.classes[root_c as usize].nodes {
                    if matches!(self.enodes[nid as usize].kind, ENodeKind::ConstI64(v) if v == val) {
                        out.push((nid, env.clone()));
                    }
                }
            }
            TermNode::ConstSym { sym } => {
                for &nid in &self.classes[root_c as usize].nodes {
                    if matches!(self.enodes[nid as usize].kind, ENodeKind::ConstSym(s) if s == sym) {
                        out.push((nid, env.clone()));
                    }
                }
            }
            TermNode::BVar { idx } => {
                for &nid in &self.classes[root_c as usize].nodes {
                    if matches!(self.enodes[nid as usize].kind, ENodeKind::BVar(i) if i == idx) {
                        out.push((nid, env.clone()));
                    }
                }
            }
            TermNode::Ref { hash_idx } => {
                let target_h = pat_pool.hashes[hash_idx as usize];
                for &nid in &self.classes[root_c as usize].nodes {
                    if matches!(self.enodes[nid as usize].kind, ENodeKind::Ref(h) if h == target_h) {
                        out.push((nid, env.clone()));
                    }
                }
            }
            TermNode::CycleRef { member_idx } => {
                for &nid in &self.classes[root_c as usize].nodes {
                    if matches!(self.enodes[nid as usize].kind, ENodeKind::CycleRef(c) if c == member_idx)
                    {
                        out.push((nid, env.clone()));
                    }
                }
            }
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                for &nid in &self.classes[root_c as usize].nodes {
                    let rec = &self.enodes[nid as usize];
                    if matches!(rec.kind, ENodeKind::Op)
                        && rec.dialect == dialect
                        && rec.op == op
                        && rec.bind_mask == bind_mask
                        && rec.orig_children.len() == args_len as usize
                    {
                        self.ematch_children_small(
                            pat_pool,
                            args_start as usize,
                            args_len as usize,
                            0,
                            nid,
                            &rec.orig_children,
                            env,
                            out,
                        );
                    }
                }
            }
        }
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
        let s_env = SmallEnv::from_hashmap(env);
        let mut raw = Vec::new();
        self.ematch_class_small(pat_pool, pat_id, class_id, &s_env, &mut raw);
        raw.into_iter()
            .map(|(nid, se)| (nid, se.to_hashmap()))
            .collect()
    }

    fn instantiate_pattern_small(
        &mut self,
        pat_pool: &TermPool,
        pat_id: u32,
        env: &SmallEnv,
    ) -> ENodeId {
        match pat_pool.nodes[pat_id as usize] {
            TermNode::Meta { id: mid } => env.get(mid).expect("unbound meta in pattern"),
            TermNode::ConstI64 { val } => self.add_i64(val),
            TermNode::ConstSym { sym } => self.add_sym(sym),
            TermNode::BVar { idx } => self.add_bvar(idx),
            TermNode::Ref { hash_idx } => self.add_ref(pat_pool.hashes[hash_idx as usize]),
            TermNode::CycleRef { member_idx } => self.add_cycle_ref(member_idx),
            TermNode::Op {
                dialect,
                op,
                bind_mask,
                args_start,
                args_len,
            } => {
                let n = args_len as usize;
                if n <= 5 {
                    let mut buf = [0u32; 5];
                    for k in 0..n {
                        let pc = pat_pool.args[(args_start as usize) + k];
                        buf[k] = self.instantiate_pattern_small(pat_pool, pc, env);
                    }
                    self.add_op(dialect, op, bind_mask, &buf[..n])
                } else {
                    let mut children = Vec::with_capacity(n);
                    for k in 0..n {
                        let pc = pat_pool.args[(args_start as usize) + k];
                        children.push(self.instantiate_pattern_small(pat_pool, pc, env));
                    }
                    self.add_op(dialect, op, bind_mask, &children)
                }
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
        let s_env = SmallEnv::from_hashmap(env);
        self.instantiate_pattern_small(pat_pool, pat_id, &s_env)
    }

    /// Runs equality saturation up to `max_iters` with default node budget (4096 e-nodes).
    pub fn saturate(&mut self, rules: &RuleBook, max_iters: usize) -> usize {
        self.saturate_with_budget(rules, max_iters, 4096)
    }

    fn run_builtin_reductions_step(
        &mut self,
        check_all: bool,
        prev_enodes: usize,
        prev_rebuild_gen: u32,
        max_enodes: usize,
    ) -> usize {
        let mut merges = 0usize;
        let cand_filter = |eg: &EGraph, nid: ENodeId| -> bool {
            if check_all || (nid as usize) >= prev_enodes {
                return true;
            }
            let c = eg.find(nid);
            eg.class_dirty_gen[c as usize] > prev_rebuild_gen
        };

        // 1. Arith ConstFold
        let arith_ops = [
            OP_ARITH_NEG,
            OP_ARITH_ADD,
            OP_ARITH_SUB,
            OP_ARITH_MUL,
            OP_ARITH_EQ,
            OP_ARITH_LT,
        ];
        let mut cands = Vec::new();
        for op in arith_ops {
            if let Some(nids) = self.op_enodes.get(&(DIALECT_ARITH, op)) {
                for &nid in nids {
                    if self.enodes[nid as usize].bind_mask == 0 && cand_filter(self, nid) {
                        cands.push(nid);
                    }
                }
            }
        }
        for nid in cands {
            if self.enodes.len() >= max_enodes {
                break;
            }
            let op = self.enodes[nid as usize].op;
            let nch = self.enodes[nid as usize].orig_children.len();
            if op == OP_ARITH_NEG && nch == 1 {
                let c0 = self.find_mut(self.enodes[nid as usize].orig_children[0]);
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
                            merges += 1;
                        }
                    }
                }
            } else if nch == 2 {
                let c0 = self.find_mut(self.enodes[nid as usize].orig_children[0]);
                let c1 = self.find_mut(self.enodes[nid as usize].orig_children[1]);
                if let (Some(a_nid), Some(b_nid)) = (
                    self.find_const_i64_in_class(c0),
                    self.find_const_i64_in_class(c1),
                ) {
                    let ENodeKind::ConstI64(av) = self.enodes[a_nid as usize].kind else {
                        unreachable!()
                    };
                    let ENodeKind::ConstI64(bv) = self.enodes[b_nid as usize].kind else {
                        unreachable!()
                    };
                    let folded = match op {
                        OP_ARITH_ADD => av.checked_add(bv),
                        OP_ARITH_SUB => av.checked_sub(bv),
                        OP_ARITH_MUL => av.checked_mul(bv),
                        OP_ARITH_EQ => Some(if av == bv { 1 } else { 0 }),
                        OP_ARITH_LT => Some(if av < bv { 1 } else { 0 }),
                        _ => None,
                    };
                    if let Some(res) = folded {
                        let lhs_nid = self.add_op(DIALECT_ARITH, op, 0, &[a_nid, b_nid]);
                        let rhs_nid = self.add_i64(res);
                        if self.find_mut(lhs_nid) == self.find_mut(nid)
                            && self.union_with_justif(
                                lhs_nid,
                                rhs_nid,
                                EdgeJustif::ConstFold { lhs_nid, rhs_nid },
                            )
                        {
                            merges += 1;
                        }
                    }
                }
            }
        }

        // 2. Core BetaReduce
        if let Some(nids) = self.op_enodes.get(&(DIALECT_CORE, OP_CORE_APP)) {
            let mut core_cands = Vec::new();
            for &nid in nids {
                let r = &self.enodes[nid as usize];
                if r.bind_mask == 0 && r.orig_children.len() == 2 && cand_filter(self, nid) {
                    core_cands.push(nid);
                }
            }
            for nid in core_cands {
                if self.enodes.len() >= max_enodes {
                    break;
                }
                let fun_c = self.find_mut(self.enodes[nid as usize].orig_children[0]);
                let arg_nid = self.enodes[nid as usize].orig_children[1];
                let lam_nids: Vec<ENodeId> = self.classes[fun_c as usize]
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
                        let out_nid = self.add_internal_term(out_tid);
                        if self.union_with_justif(
                            lhs_nid,
                            out_nid,
                            EdgeJustif::Beta {
                                lhs_nid,
                                rhs_nid: out_nid,
                            },
                        ) {
                            merges += 1;
                        }
                    }
                }
            }
        }

        // 3. TreeReduce (Δ)
        if let Some(nids) = self.op_enodes.get(&(DIALECT_TREE, OP_TREE_APP)) {
            let mut tree_cands = Vec::new();
            for &nid in nids {
                let r = &self.enodes[nid as usize];
                if r.bind_mask == 0 && r.orig_children.len() == 2 && cand_filter(self, nid) {
                    tree_cands.push(nid);
                }
            }
            for nid in tree_cands {
                if self.enodes.len() >= max_enodes {
                    break;
                }
                merges += self.try_tree_reduce_enode(nid);
            }
        }

        // 4. TriageReduce (▽)
        if let Some(nids) = self.op_enodes.get(&(DIALECT_TRIAGE, OP_TRIAGE_APP)) {
            let mut tri_cands = Vec::new();
            for &nid in nids {
                let r = &self.enodes[nid as usize];
                if r.bind_mask == 0 && r.orig_children.len() == 2 && cand_filter(self, nid) {
                    tri_cands.push(nid);
                }
            }
            for nid in tri_cands {
                if self.enodes.len() >= max_enodes {
                    break;
                }
                merges += self.try_triage_reduce_enode(nid);
            }
        }

        // 5. CapReduce (DIALECT_CAP)
        let cap_ops = [OP_CAP_ATTEN, OP_CAP_LOAD, OP_CAP_SCRUB];
        let mut cap_cands = Vec::new();
        for op in cap_ops {
            if let Some(nids) = self.op_enodes.get(&(DIALECT_CAP, op)) {
                for &nid in nids {
                    if self.enodes[nid as usize].bind_mask == 0 && cand_filter(self, nid) {
                        cap_cands.push(nid);
                    }
                }
            }
        }
        for nid in cap_cands {
            if self.enodes.len() >= max_enodes {
                break;
            }
            merges += self.try_cap_reduce_enode(nid);
        }

        merges
    }

    fn enode_cost_using_class_best(&self, nid: ENodeId) -> u32 {
        let rec = &self.enodes[nid as usize];
        match rec.kind {
            ENodeKind::ConstI64(_) | ENodeKind::ConstSym(_) | ENodeKind::BVar(_) | ENodeKind::Ref(_) | ENodeKind::CycleRef(_) => 1,
            ENodeKind::Op => {
                let mut sum = 1u32;
                for &cnid in &rec.orig_children {
                    let cc = self.find(cnid);
                    sum = sum.saturating_add(self.class_best_rep[cc as usize].0);
                }
                sum
            }
        }
    }

    fn refresh_class_best_from_dp(&mut self) {
        let best = self.compute_best_costs();
        for cid_u in 0..self.classes.len() {
            if self.uf_parent[cid_u] == cid_u as EClassId && best[cid_u].0 != u32::MAX {
                self.class_best_rep[cid_u] = best[cid_u];
            }
        }
    }

    fn run_rules_step(
        &mut self,
        rules: &RuleBook,
        run_directed: bool,
        run_structural: bool,
        check_all: bool,
        prev_enodes: usize,
        prev_rebuild_gen: u32,
        max_enodes: usize,
    ) -> usize {
        let mut pending: Vec<(u32, u32, u32, SmallEnv, ENodeId)> = Vec::new();
        let mut matches = Vec::new();
        let empty_env = SmallEnv::new();

        for (rule_idx, rule) in rules.rules.iter().enumerate() {
            if self.enodes.len() + pending.len() >= max_enodes {
                break;
            }
            let is_struct = Self::is_structural_or_ac_rule(&rules.pats, rule.lhs, rule.rhs);
            if (is_struct && !run_structural) || (!is_struct && !run_directed) {
                continue;
            }
            match rules.pats.nodes[rule.lhs as usize] {
                TermNode::Op { dialect, op, .. } => {
                    let Some(nids) = self.op_enodes.get(&(dialect, op)) else {
                        continue;
                    };
                    let n_nids = nids.len();
                    for ni in 0..n_nids {
                        let nid = self.op_enodes[&(dialect, op)][ni];
                        let c = self.find(nid);
                        if !check_all
                            && (nid as usize) < prev_enodes
                            && self.class_dirty_gen[c as usize] <= prev_rebuild_gen
                        {
                            continue;
                        }
                        if is_struct && self.enode_cost_using_class_best(nid) > self.class_best_rep[c as usize].0 {
                            continue;
                        }
                        // Skip duplicate congruent e-nodes that share the exact same canonical key.
                        let ckey = self.canonical_key_for_record(nid);
                        if let Some(&canon_rep) = self.hashcons.get(&ckey) {
                            if canon_rep != nid {
                                continue;
                            }
                        }
                        matches.clear();
                        self.ematch_node_small(&rules.pats, rule.lhs, nid, &empty_env, &mut matches);
                        for (matched_nid, env) in matches.drain(..) {
                            pending.push((rule_idx as u32, rule.lhs, rule.rhs, env, matched_nid));
                            if self.enodes.len() + pending.len() >= max_enodes {
                                break;
                            }
                        }
                        if self.enodes.len() + pending.len() >= max_enodes {
                            break;
                        }
                    }
                }
                _ => {
                    for cid_u in 0..self.uf_parent.len() {
                        let cid = cid_u as EClassId;
                        if self.uf_parent[cid_u] != cid {
                            continue;
                        }
                        if !check_all
                            && cid_u < prev_enodes
                            && self.class_dirty_gen[cid_u] <= prev_rebuild_gen
                        {
                            continue;
                        }
                        matches.clear();
                        self.ematch_class_small(&rules.pats, rule.lhs, cid, &empty_env, &mut matches);
                        for (matched_nid, env) in matches.drain(..) {
                            pending.push((rule_idx as u32, rule.lhs, rule.rhs, env, matched_nid));
                            if self.enodes.len() + pending.len() >= max_enodes {
                                break;
                            }
                        }
                        if self.enodes.len() + pending.len() >= max_enodes {
                            break;
                        }
                    }
                }
            }
        }

        let mut merges = 0usize;
        for (rule_id, pat_lhs, pat_rhs, env, matched_nid) in pending {
            if self.enodes.len() >= max_enodes {
                break;
            }
            let lhs_inst = self.instantiate_pattern_small(&rules.pats, pat_lhs, &env);
            if self.find_mut(lhs_inst) != self.find_mut(matched_nid) {
                continue;
            }
            let rhs_inst = self.instantiate_pattern_small(&rules.pats, pat_rhs, &env);
            let mut env_vec: Vec<(u32, ENodeId)> = env.iter().collect();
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
                merges += 1;
            }
        }
        merges
    }

    /// Runs directed / shrinking rules + built-in reductions to fixed point (zero AC explosion!).
    pub fn saturate_directed(
        &mut self,
        rules: &RuleBook,
        max_iters: usize,
        max_enodes: usize,
    ) -> usize {
        let mut total_merges = 0usize;
        let mut prev_enodes = 0usize;
        let mut prev_rebuild_gen = 0u32;
        for iter in 0..max_iters {
            if self.enodes.len() >= max_enodes {
                break;
            }
            let iter_start_enodes = self.enodes.len();
            let iter_start_rebuild = self.rebuild_gen;
            let check_all = iter == 0;

            let m_builtin = self.run_builtin_reductions_step(
                check_all,
                prev_enodes,
                prev_rebuild_gen,
                max_enodes,
            );
            let r1 = self.rebuild();
            let m_rules = self.run_rules_step(
                rules,
                true,
                false,
                check_all,
                prev_enodes,
                prev_rebuild_gen,
                max_enodes,
            );
            let r2 = self.rebuild();

            let m = m_builtin + m_rules;
            total_merges += m;
            prev_enodes = iter_start_enodes;
            prev_rebuild_gen = iter_start_rebuild;
            if m == 0 && !r1 && !r2 {
                break;
            }
        }
        total_merges
    }

    /// Runs equality saturation up to `max_iters` and `max_enodes` over `rules` + built-in
    /// `ConstFold`, `BetaReduce`, `TreeReduce`, `TriageReduce`, and `CapReduce` rules!
    pub fn saturate_with_budget(
        &mut self,
        rules: &RuleBook,
        max_iters: usize,
        max_enodes: usize,
    ) -> usize {
        let mut total_merges = 0usize;
        // First collapse directed/shrinking + built-in reductions cleanly before AC expansion.
        total_merges += self.saturate_directed(rules, max_iters, max_enodes);

        let mut prev_enodes = 0usize;
        let mut prev_rebuild_gen = 0u32;
        for iter in 0..max_iters {
            if self.enodes.len() >= max_enodes {
                break;
            }
            let iter_start_enodes = self.enodes.len();
            let iter_start_rebuild = self.rebuild_gen;
            let check_all = iter == 0;

            let m_rules = self.run_rules_step(
                rules,
                true,
                true,
                check_all,
                prev_enodes,
                prev_rebuild_gen,
                max_enodes,
            );
            let r1 = self.rebuild();
            let m_builtin = self.run_builtin_reductions_step(
                true,
                0,
                0,
                max_enodes,
            );
            let r2 = self.rebuild();
            let m = m_rules + m_builtin;
            total_merges += m;
            prev_enodes = iter_start_enodes;
            prev_rebuild_gen = iter_start_rebuild;
            if m == 0 && !r1 && !r2 {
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
                let cap_nids: Vec<ENodeId> = self.classes[c_cls as usize].nodes.clone();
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
                let mem_rep = self.class_best_rep[mem_cls as usize].1;

                // Rule 2: load(mem, atten(c, so, ss, rp), idx) -> load(mem, c, so + idx)
                let atten_nids: Vec<ENodeId> = self.classes[cap_cls as usize]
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
                let store_nids: Vec<ENodeId> = self.classes[mem_cls as usize]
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
                let cap2_nids: Vec<ENodeId> = self.classes[cap_cls as usize].nodes.clone();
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
                    let c1_nids: Vec<ENodeId> = self.classes[c1_cls as usize].nodes.clone();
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
                let store_nids: Vec<ENodeId> = self.classes[mem_cls as usize]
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
                let c2_nids: Vec<ENodeId> = self.classes[sc_cls as usize].nodes.clone();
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
                    let c1_nids: Vec<ENodeId> = self.classes[c1_cls as usize].nodes.clone();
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
        self.classes.get(class_id as usize).and_then(|cd| {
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
        let f2_nids: Vec<ENodeId> = self.classes[f2_c as usize]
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
            let f1_nids: Vec<ENodeId> = self.classes[f1_c as usize]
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
                let Some(leaf_nid) = self.classes[leaf_c as usize]
                    .nodes
                    .iter()
                    .copied()
                    .find(|&id| self.is_tree_leaf_enode(id))
                else {
                    continue;
                };
                let a_nids: Vec<ENodeId> = self.classes[a_c as usize].nodes.clone();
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
                        if let Some(al_leaf) = self.classes[al_c as usize]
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
                            let al_nids: Vec<ENodeId> = self.classes[al_c as usize]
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
                                if let Some(all_leaf) = self.classes[all_c as usize]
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
        let f2_nids: Vec<ENodeId> = self.classes[f2_c as usize]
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
            let f1_nids: Vec<ENodeId> = self.classes[f1_c as usize]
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
                let Some(leaf_nid) = self.classes[leaf_c as usize]
                    .nodes
                    .iter()
                    .copied()
                    .find(|&id| self.is_triage_leaf_enode(id))
                else {
                    continue;
                };
                let a_nids: Vec<ENodeId> = self.classes[a_c as usize].nodes.clone();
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
                        if let Some(al_leaf) = self.classes[al_c as usize]
                            .nodes
                            .iter()
                            .copied()
                            .find(|&id| self.is_triage_leaf_enode(id))
                        {
                            // Rule 2: ((▽ (▽ x)) y) z -> (x z) (y z)
                            let exact_a =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[al_leaf, x_nid]);
                            let tf1 =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[leaf_nid, exact_a]);
                            let tf2 = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf1, y_nid]);
                            let lhs_nid =
                                self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[tf2, z_orig]);
                            let xz = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[x_nid, z_orig]);
                            let yz = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[y_nid, z_orig]);
                            let rhs_nid = self.add_op(DIALECT_TRIAGE, OP_TRIAGE_APP, 0, &[xz, yz]);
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
                            let al_nids: Vec<ENodeId> = self.classes[al_c as usize]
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
                            let z_nids: Vec<ENodeId> = self.classes[z_c as usize].nodes.clone();
                            for al_nid in al_nids {
                                let all_c =
                                    self.find_mut(self.enodes[al_nid as usize].orig_children[0]);
                                let w_nid = self.enodes[al_nid as usize].orig_children[1];
                                let Some(all_leaf) = self.classes[all_c as usize]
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
                                        if let Some(zl_leaf) = self.classes[zl_c as usize]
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
                                            let zl_nids: Vec<ENodeId> = self.classes[zl_c as usize]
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
                                                let Some(zll_leaf) = self.classes[zll_c as usize]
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
    fn compute_best_costs(&self) -> Vec<(u32, ENodeId)> {
        let n = self.classes.len();
        let mut best_cost: Vec<(u32, ENodeId)> = vec![(u32::MAX, 0); n];
        loop {
            let mut changed = false;
            for cid_u in 0..n {
                if self.uf_parent[cid_u] != cid_u as EClassId {
                    continue;
                }
                for &nid in &self.classes[cid_u].nodes {
                    let rec = &self.enodes[nid as usize];
                    let cost = match rec.kind {
                        ENodeKind::ConstI64(_) | ENodeKind::ConstSym(_) | ENodeKind::BVar(_) | ENodeKind::Ref(_) | ENodeKind::CycleRef(_) => {
                            Some(1u32)
                        }
                        ENodeKind::Op => {
                            let mut sum = 1u32;
                            let mut ok = true;
                            for &child_nid in &rec.orig_children {
                                let cc = self.find(child_nid);
                                let ccost = best_cost[cc as usize].0;
                                if ccost != u32::MAX {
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
                        if c < best_cost[cid_u].0 {
                            best_cost[cid_u] = (c, nid);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        best_cost
    }

    /// `(best_nid, best_term_id)` (breaking cycles cleanly via fixed-point cost DP).
    pub fn extract_best(&mut self, class_id: EClassId) -> (ENodeId, u32) {
        let best_cost = self.compute_best_costs();
        let root_c = self.find_mut(class_id);
        let best_nid = self.build_extracted_node(root_c, &best_cost);
        let tid = self.enodes[best_nid as usize].term_id;
        (best_nid, tid)
    }

    fn build_extracted_node(
        &mut self,
        class_id: EClassId,
        best_cost: &[(u32, ENodeId)],
    ) -> ENodeId {
        let rc = self.find_mut(class_id);
        let (_, chosen_nid) = best_cost[rc as usize];
        let rec = self.enodes[chosen_nid as usize].clone();
        match rec.kind {
            ENodeKind::ConstI64(_) | ENodeKind::ConstSym(_) | ENodeKind::BVar(_) | ENodeKind::Ref(_) | ENodeKind::CycleRef(_) => chosen_nid,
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
        let mut parent: FastMap<ENodeId, (ENodeId, ProofEdge)> = FastMap::default();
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

    /// Saturates (directed shrinking rules first, plus bounded structural/AC rounds),
    /// extracts the minimum-cost equivalent term, generates a `ProofPool`,
    /// AND verifies it through the Verus-verified `verify_proof` kernel!
    pub fn simplify_and_verify(
        &mut self,
        rules: &RuleBook,
        root_nid: ENodeId,
        max_iters: usize,
    ) -> Result<(u32, ProofPool, u32), ProofError> {
        // Phase 1: Run all directed / shrinking / lowering rules + built-in reductions to fixed point.
        self.saturate_directed(rules, max_iters, 4096);

        // Phase 2: Run up to 2 bounded structural/AC rounds (e.g. for `0 + x -> x + 0 -> x`
        // or `(1 + x) + 2 -> x + 3`), stopping immediately once extraction cost stops improving!
        let has_struct = rules
            .rules
            .iter()
            .any(|r| Self::is_structural_or_ac_rule(&rules.pats, r.lhs, r.rhs));
        if has_struct && max_iters > 0 {
            self.refresh_class_best_from_dp();
            let ac_rounds = max_iters.min(2);
            let mut prev_best_cost = self.class_best_rep[self.find(root_nid) as usize].0;
            for round in 0..ac_rounds {
                let ac_budget = (self.enodes.len() + 64).min(512);
                if self.enodes.len() >= ac_budget {
                    break;
                }
                let m_ac = self.run_rules_step(rules, false, true, round == 0, 0, 0, ac_budget);
                let r1 = self.rebuild();
                let m_dir = self.saturate_directed(rules, max_iters, 4096);
                if m_ac == 0 && !r1 && m_dir == 0 {
                    break;
                }
                self.refresh_class_best_from_dp();
                let new_cost = self.class_best_rep[self.find(root_nid) as usize].0;
                if new_cost >= prev_best_cost && round == 0 && m_dir == 0 {
                    // Structural rules did not unlock any shrinking reduction; skip further AC blowup.
                    break;
                }
                prev_best_cost = new_cost;
            }
        }

        let (best_nid, best_tid) = self.extract_best(root_nid);
        let mut pb = ProofBuilder::new();
        let proof_root = self.explain(root_nid, best_nid, &mut pb);
        let proofs = pb.into_pool();
        let (pl, pr) = verify_proof(rules, &self.pool, &proofs, proof_root)?;
        debug_assert_eq!(pl, self.enodes[root_nid as usize].term_id);
        debug_assert_eq!(pr, best_tid);
        Ok((best_tid, proofs, proof_root))
    }

    /// Saturates up to `max_iters` (exiting early as soon as `a_nid` and `b_nid` unify!)
    /// and returns a Verus-verified `(ProofPool, proof_step_id)` proving `a ≡ b`.
    pub fn prove_equiv(
        &mut self,
        rules: &RuleBook,
        a_nid: ENodeId,
        b_nid: ENodeId,
        max_iters: usize,
    ) -> Result<Option<(ProofPool, u32)>, ProofError> {
        // Fast path: check immediately, then run directed saturation to fixed point.
        if self.find_mut(a_nid) != self.find_mut(b_nid) {
            self.saturate_directed(rules, max_iters, 4096);
        }
        if self.find_mut(a_nid) != self.find_mut(b_nid) {
            let mut prev_enodes = 0usize;
            let mut prev_rebuild_gen = 0u32;
            for iter in 0..max_iters {
                if self.enodes.len() >= 4096 {
                    break;
                }
                let iter_start_enodes = self.enodes.len();
                let iter_start_rebuild = self.rebuild_gen;
                let check_all = iter == 0;

                let m_rules = self.run_rules_step(
                    rules,
                    true,
                    true,
                    check_all,
                    prev_enodes,
                    prev_rebuild_gen,
                    4096,
                );
                let r1 = self.rebuild();
                let m_builtin = self.run_builtin_reductions_step(true, 0, 0, 4096);
                let r2 = self.rebuild();
                if self.find_mut(a_nid) == self.find_mut(b_nid) {
                    break;
                }
                prev_enodes = iter_start_enodes;
                prev_rebuild_gen = iter_start_rebuild;
                if m_rules == 0 && !r1 && m_builtin == 0 && !r2 {
                    break;
                }
            }
        }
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

    fn init_slate_egraph_db() -> SlateDb<slate::MemStorage> {
        let mut db = SlateDb::open_in_memory().expect("open_in_memory");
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
        db.define_attr(":eg/ref", AttrSchema::new(ValueType::Bin));
        db.define_attr(":eg/cycle-ref", AttrSchema::new(ValueType::Int));
        db
    }

    /// Incrementally synchronizes this e-graph's canonicalized e-nodes into a persistent
    /// `SlateDb<MemStorage>` cache (`self.slate_cache`), transacting only newly-added e-nodes
    /// and class/child updates for merged e-classes.
    pub fn sync_slate_db(&mut self) -> Result<&SlateDb<slate::MemStorage>, slate::SlateError> {
        if self.slate_cache.is_none() {
            let db = Self::init_slate_egraph_db();
            self.slate_cache = Some(SlateEGraphCache {
                db,
                synced_enodes: 0,
                entity_eids: Vec::new(),
                synced_classes: Vec::new(),
                synced_children: Vec::new(),
            });
        }

        // Compute canonical class + child classes up front before mutably borrowing `slate_cache`.
        let total = self.enodes.len();
        let mut cur_classes = Vec::with_capacity(total);
        let mut cur_children = Vec::with_capacity(total);
        for idx in 0..total {
            cur_classes.push(self.find(self.enodes[idx].id));
            let mut ch = Vec::with_capacity(self.enodes[idx].orig_children.len().min(3));
            for (ci, &cnid) in self.enodes[idx].orig_children.iter().enumerate() {
                if ci >= 3 {
                    break;
                }
                ch.push(self.find(cnid));
            }
            cur_children.push(ch);
        }

        let cache = self.slate_cache.as_mut().unwrap();
        let prev = cache.synced_enodes;
        let mut tx = TxBuilder::new();
        let mut has_ops = false;

        // 1. Delta updates for previously synced e-nodes whose canonical class or child classes merged.
        for idx in 0..prev {
            let eid = cache.entity_eids[idx];
            if cur_classes[idx] != cache.synced_classes[idx] {
                tx = tx.retract_attr(EntityArg::Id(eid), ":eg/class");
                tx.push_assert(
                    EntityArg::Id(eid),
                    ":eg/class",
                    TxVal::Int(cur_classes[idx] as i64),
                );
                cache.synced_classes[idx] = cur_classes[idx];
                has_ops = true;
            }
            for ci in 0..cur_children[idx].len() {
                if cur_children[idx][ci] != cache.synced_children[idx][ci] {
                    let c_attr = match ci {
                        0 => ":eg/c0",
                        1 => ":eg/c1",
                        _ => ":eg/c2",
                    };
                    tx = tx.retract_attr(EntityArg::Id(eid), c_attr);
                    tx.push_assert(
                        EntityArg::Id(eid),
                        c_attr,
                        TxVal::Int(cur_children[idx][ci] as i64),
                    );
                    cache.synced_children[idx][ci] = cur_children[idx][ci];
                    has_ops = true;
                }
            }
        }

        // 2. Insert newly added e-nodes [prev..total].
        for idx in prev..total {
            let rec = &self.enodes[idx];
            let tmp = -((idx as i64) + 1);
            tx.push_assert(EntityArg::Temp(tmp), ":eg/nid", TxVal::Int(rec.id as i64));
            tx.push_assert(
                EntityArg::Temp(tmp),
                ":eg/class",
                TxVal::Int(cur_classes[idx] as i64),
            );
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
                ENodeKind::Ref(h) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/ref", TxVal::Bin(h.to_vec()));
                }
                ENodeKind::CycleRef(c) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/cycle-ref", TxVal::Int(c as i64));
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
                    for (ci, &ccls) in cur_children[idx].iter().enumerate() {
                        let c_attr = match ci {
                            0 => ":eg/c0",
                            1 => ":eg/c1",
                            _ => ":eg/c2",
                        };
                        tx.push_assert(EntityArg::Temp(tmp), c_attr, TxVal::Int(ccls as i64));
                    }
                }
            }
            has_ops = true;
        }

        if has_ops {
            let report = cache.db.transact(tx)?;
            for idx in prev..total {
                let tmp = -((idx as i64) + 1);
                let eid = report.tempids[&tmp];
                cache.entity_eids.push(eid);
                cache.synced_classes.push(cur_classes[idx]);
                cache.synced_children.push(cur_children[idx].clone());
            }
            cache.synced_enodes = total;
        }
        Ok(&self.slate_cache.as_ref().unwrap().db)
    }

    fn build_slate_ematch_query(
        pat_pool: &TermPool,
        pat_id: u32,
    ) -> (Query, Vec<(u32, Var)>) {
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
                TermNode::Ref { hash_idx } => {
                    let h = pat_pool.hashes[hash_idx as usize];
                    let en_v = alloc_var(next_var);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/ref".into(),
                        v: SlateTerm::Const(slate::QueryVal::Bin(h.to_vec())),
                    });
                }
                TermNode::CycleRef { member_idx } => {
                    let en_v = alloc_var(next_var);
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/class".into(),
                        v: SlateTerm::Var(cls_var),
                    });
                    clauses.push(WhereClause::Pattern {
                        e: SlateTerm::Var(en_v),
                        a: ":eg/cycle-ref".into(),
                        v: SlateTerm::Const(slate::QueryVal::Int(member_idx as i64)),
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
                        let child_cls_v =
                            if let TermNode::Meta { id: mid } = pat_pool.nodes[pat_c as usize] {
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
        (query, meta_list)
    }

    fn run_slate_ematch_query(
        db: &SlateDb<slate::MemStorage>,
        pat_pool: &TermPool,
        pat_id: u32,
    ) -> Result<Vec<(EClassId, HashMap<u32, EClassId>)>, slate::SlateError> {
        let (query, meta_list) = Self::build_slate_ematch_query(pat_pool, pat_id);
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

    /// Incrementally syncs this e-graph into its persistent `SlateDb` cache and executes
    /// `pat_pool[pat_id]` via `slate`'s query planner + `wcoj` Leapfrog Triejoin!
    pub fn ematch_via_slate_incremental(
        &mut self,
        pat_pool: &TermPool,
        pat_id: u32,
    ) -> Result<Vec<(EClassId, HashMap<u32, EClassId>)>, slate::SlateError> {
        let db = self.sync_slate_db()?;
        Self::run_slate_ematch_query(db, pat_pool, pat_id)
    }

    /// Materializes this e-graph's canonicalized e-nodes into a fresh `slate::SlateDb`
    /// so any pattern (including cyclic multi-joins) can be e-matched via `slate::wcoj`.
    pub fn materialize_slate_db(&self) -> Result<SlateDb<slate::MemStorage>, slate::SlateError> {
        let mut db = Self::init_slate_egraph_db();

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
                ENodeKind::Ref(h) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/ref", TxVal::Bin(h.to_vec()));
                }
                ENodeKind::CycleRef(c) => {
                    tx.push_assert(EntityArg::Temp(tmp), ":eg/cycle-ref", TxVal::Int(c as i64));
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
        Self::run_slate_ematch_query(&db, pat_pool, pat_id)
    }
}
