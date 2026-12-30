use std::collections::{BTreeMap, BTreeSet, VecDeque};

use slate::collation::{encode_bytes_key16, CollationKey16, RANK_BIN, RANK_STR};
use slate::{
    AttrSchema, Cardinality, EntityArg, MemStorage, SlateDb, SlateError, TxBuilder, TxVal,
    UniqueMode, ValueType,
};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::Val64;

use crate::dialect::{
    collect_term_refs, export_term_wire, hash_scc_component, hash_term_blake3, import_term_wire,
    import_term_wire_bounded, rewrite_term_refs, StrataCodecError,
};
use crate::proof::{verify_proof, ProofError, ProofPool, ProofStep, RuleBook};
use crate::term::{check_pool_wf, TermNode, TermPool};

#[derive(Debug)]
pub enum LatticeStoreError {
    Slate(SlateError),
    Codec(StrataCodecError),
    Proof(ProofError),
    NotFound,
    CorruptEntry,
    /// A proof-carrying patch edit was rejected because no verified proof connects old_hash ≡ new_hash.
    UnverifiedPatchEdit,
}

impl From<SlateError> for LatticeStoreError {
    fn from(e: SlateError) -> Self {
        LatticeStoreError::Slate(e)
    }
}

impl From<StrataCodecError> for LatticeStoreError {
    fn from(e: StrataCodecError) -> Self {
        LatticeStoreError::Codec(e)
    }
}

impl From<ProofError> for LatticeStoreError {
    fn from(e: ProofError) -> Self {
        LatticeStoreError::Proof(e)
    }
}

/// Content-addressed persistent codebase & proof store backed by `slate::SlateDb` + `strata`.
pub struct LatticeStore<S: slate::Storage> {
    pub db: SlateDb<S>,
}

impl LatticeStore<MemStorage> {
    pub fn open_in_memory() -> Result<Self, LatticeStoreError> {
        let db = SlateDb::open_in_memory()?;
        Self::init_schema(db)
    }
}

impl<S: slate::Storage> LatticeStore<S> {
    pub fn open(storage: S) -> Result<Self, LatticeStoreError> {
        let db = SlateDb::open(storage)?;
        Self::init_schema(db)
    }

    fn init_schema(mut db: SlateDb<S>) -> Result<Self, LatticeStoreError> {
        db.define_attr(
            ":term/hash",
            AttrSchema::new(ValueType::Bin).unique(UniqueMode::Identity),
        );
        db.define_attr(":term/kind", AttrSchema::new(ValueType::Str));
        db.define_attr(":term/dialect", AttrSchema::new(ValueType::Int));
        db.define_attr(":term/op", AttrSchema::new(ValueType::Int));
        db.define_attr(":term/wire", AttrSchema::new(ValueType::Bin));
        db.define_attr(
            ":term/dep",
            AttrSchema::new(ValueType::Bin).cardinality(Cardinality::Many),
        );

        db.define_attr(
            ":proof/lhs-hash",
            AttrSchema::new(ValueType::Bin).cardinality(Cardinality::Many),
        );
        db.define_attr(":proof/rhs-hash", AttrSchema::new(ValueType::Bin));
        db.define_attr(":proof/lhs-eid", AttrSchema::new(ValueType::Ref));
        db.define_attr(":proof/rhs-eid", AttrSchema::new(ValueType::Ref));
        db.define_attr(":proof/steps", AttrSchema::new(ValueType::Int));
        db.define_attr(":proof/verified", AttrSchema::new(ValueType::Bool));

        // Unison-style mutable name bindings -> immutable content-addressed BLAKE3 hashes
        db.define_attr(
            ":name/sym",
            AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
        );
        db.define_attr(":name/hash", AttrSchema::new(ValueType::Bin));

        // Persisted equational rewrite rules
        db.define_attr(
            ":rule/name",
            AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
        );
        db.define_attr(":rule/lhs-hash", AttrSchema::new(ValueType::Bin));
        db.define_attr(":rule/rhs-hash", AttrSchema::new(ValueType::Bin));

        // Unison-style VCS: immutable Namespaces, Proof-Carrying Patches, Causals, Branches
        db.define_attr(
            ":ns/hash",
            AttrSchema::new(ValueType::Bin).unique(UniqueMode::Identity),
        );
        db.define_attr(":ns/wire", AttrSchema::new(ValueType::Bin));

        db.define_attr(
            ":patch/hash",
            AttrSchema::new(ValueType::Bin).unique(UniqueMode::Identity),
        );
        db.define_attr(":patch/wire", AttrSchema::new(ValueType::Bin));

        db.define_attr(
            ":causal/hash",
            AttrSchema::new(ValueType::Bin).unique(UniqueMode::Identity),
        );
        db.define_attr(":causal/wire", AttrSchema::new(ValueType::Bin));

        db.define_attr(
            ":branch/name",
            AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
        );
        db.define_attr(":branch/head", AttrSchema::new(ValueType::Bin));

        // Content-addressed compiled artifact cache: (term_hash, target_arch, opt_level) -> code + proof
        db.define_attr(
            ":cache/key",
            AttrSchema::new(ValueType::Bin).unique(UniqueMode::Identity),
        );
        db.define_attr(":cache/code", AttrSchema::new(ValueType::Bin));
        db.define_attr(":cache/proof", AttrSchema::new(ValueType::Bin));

        Ok(Self { db })
    }

    fn find_eid_by_bin_attr(&self, attr: &str, target: &[u8]) -> Result<Option<u64>, LatticeStoreError> {
        let a = self.db.attr_id(attr).ok_or(LatticeStoreError::NotFound)?;
        let k = encode_bytes_key16(RANK_BIN, target);
        for ent in self.db.scan_ave_range(a, &k, &k)? {
            if let Some(bytes) = self.read_bin_val(ent.v) {
                if bytes.as_slice() == target {
                    return Ok(Some(ent.e));
                }
            }
        }
        Ok(None)
    }

    fn find_eid_by_str_attr(&self, attr: &str, target: &str) -> Result<Option<u64>, LatticeStoreError> {
        let a = self.db.attr_id(attr).ok_or(LatticeStoreError::NotFound)?;
        let k = encode_bytes_key16(RANK_STR, target.as_bytes());
        for ent in self.db.scan_ave_range(a, &k, &k)? {
            if self.read_str_val(ent.v).as_deref() == Some(target) {
                return Ok(Some(ent.e));
            }
        }
        Ok(None)
    }

    pub fn put_term(&mut self, pool: &TermPool, id: u32) -> Result<[u8; 32], LatticeStoreError> {
        let (digest, wire) = export_term_wire(pool, id)?;
        let deps = collect_term_refs(pool, id);
        let hash_bytes = digest.to_vec();
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(EntityArg::Temp(tmp), ":term/hash", TxVal::Bin(hash_bytes));
        match pool.nodes[id as usize] {
            TermNode::ConstI64 { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("const_i64".into()));
            }
            TermNode::ConstSym { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("const_sym".into()));
            }
            TermNode::BVar { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("bvar".into()));
            }
            TermNode::Meta { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("meta".into()));
            }
            TermNode::Ref { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("ref".into()));
            }
            TermNode::CycleRef { .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("cycle_ref".into()));
            }
            TermNode::Op { dialect, op, .. } => {
                tx.push_assert(EntityArg::Temp(tmp), ":term/kind", TxVal::Str("op".into()));
                tx.push_assert(
                    EntityArg::Temp(tmp),
                    ":term/dialect",
                    TxVal::Int(dialect as i64),
                );
                tx.push_assert(EntityArg::Temp(tmp), ":term/op", TxVal::Int(op as i64));
            }
        }
        tx.push_assert(EntityArg::Temp(tmp), ":term/wire", TxVal::Bin(wire));
        for dep in deps {
            tx.push_assert(EntityArg::Temp(tmp), ":term/dep", TxVal::Bin(dep.to_vec()));
        }
        self.db.transact(tx)?;
        Ok(digest)
    }

    /// Stores each member of a mutually recursive SCC and returns `(scc_hash, member_hashes)`.
    pub fn put_scc(
        &mut self,
        pool: &TermPool,
        member_ids: &[u32],
    ) -> Result<([u8; 32], Vec<[u8; 32]>), LatticeStoreError> {
        for &mid in member_ids {
            self.put_term(pool, mid)?;
        }
        Ok(hash_scc_component(pool, member_ids)?)
    }

    /// Returns all direct `TermNode::Ref` digests that `hash` depends on.
    pub fn get_term_deps(&self, hash: &[u8; 32]) -> Result<Vec<[u8; 32]>, LatticeStoreError> {
        let Some(eid) = self.find_term_eid(hash)? else {
            return Ok(Vec::new());
        };
        let a_dep = self.db.attr_id(":term/dep").ok_or(LatticeStoreError::NotFound)?;
        let mut out = BTreeSet::new();
        for ent in self.db.scan_eav(eid, Some(a_dep))? {
            if let Some(b) = self.read_bin_val(ent.v) {
                if b.len() == 32 {
                    let mut arr = [0u8; 32];
                    arr.copy_from_slice(&b);
                    out.insert(arr);
                }
            }
        }
        Ok(out.into_iter().collect())
    }

    /// Indexed reverse-dependency lookup: returns all stored term hashes that directly
    /// reference `target_hash` via `TermNode::Ref`.
    pub fn get_reverse_deps(&self, target_hash: &[u8; 32]) -> Result<Vec<[u8; 32]>, LatticeStoreError> {
        let a_dep = self.db.attr_id(":term/dep").ok_or(LatticeStoreError::NotFound)?;
        let a_hash = self.db.attr_id(":term/hash").ok_or(LatticeStoreError::NotFound)?;
        let k = encode_bytes_key16(RANK_BIN, target_hash);
        let mut out = BTreeSet::new();
        for ent in self.db.scan_ave_range(a_dep, &k, &k)? {
            if let Some(b) = self.read_bin_val(ent.v) {
                if b.as_slice() == target_hash {
                    for he in self.db.scan_eav(ent.e, Some(a_hash))? {
                        if let Some(hb) = self.read_bin_val(he.v) {
                            if hb.len() == 32 {
                                let mut arr = [0u8; 32];
                                arr.copy_from_slice(&hb);
                                out.insert(arr);
                            }
                        }
                    }
                }
            }
        }
        Ok(out.into_iter().collect())
    }

    pub fn find_term_eid(&self, hash: &[u8; 32]) -> Result<Option<u64>, LatticeStoreError> {
        self.find_eid_by_bin_attr(":term/hash", hash)
    }

    fn read_bin_val(&self, raw: u64) -> Option<Vec<u8>> {
        self.db
            .store
            .read_bytes(StrataRef { slot_base: 0, val: Val64 { raw } })
    }

    pub fn get_term(
        &self,
        hash: &[u8; 32],
        out_pool: &mut TermPool,
    ) -> Result<u32, LatticeStoreError> {
        let eid = self
            .find_term_eid(hash)?
            .ok_or(LatticeStoreError::NotFound)?;
        let a_wire = self.db.attr_id(":term/wire").ok_or(LatticeStoreError::NotFound)?;
        let entries = self.db.scan_eav(eid, Some(a_wire))?;
        let ent = entries.first().ok_or(LatticeStoreError::NotFound)?;
        let bytes = self
            .read_bin_val(ent.v)
            .ok_or(LatticeStoreError::CorruptEntry)?;
        let (digest, id) = import_term_wire(&bytes, out_pool)?;
        if &digest != hash {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(id)
    }

    /// Verifies `proofs[root_id]` through the Verus-verified `verify_proof` kernel, then
    /// persists `lhs`, `rhs`, and the verified equivalence `(lhs ≡ rhs)` in `slate::SlateDb`.
    pub fn put_verified_proof(
        &mut self,
        rules: &RuleBook,
        pool: &TermPool,
        proofs: &ProofPool,
        root_id: u32,
    ) -> Result<([u8; 32], [u8; 32]), LatticeStoreError> {
        let (lhs_id, rhs_id) = verify_proof(rules, pool, proofs, root_id)?;
        let lhs_hash = self.put_term(pool, lhs_id)?;
        let rhs_hash = self.put_term(pool, rhs_id)?;
        let lhs_eid = self
            .find_term_eid(&lhs_hash)?
            .ok_or(LatticeStoreError::CorruptEntry)?;
        let rhs_eid = self
            .find_term_eid(&rhs_hash)?
            .ok_or(LatticeStoreError::CorruptEntry)?;

        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":proof/lhs-hash",
            TxVal::Bin(lhs_hash.to_vec()),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":proof/rhs-hash",
            TxVal::Bin(rhs_hash.to_vec()),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":proof/lhs-eid",
            TxVal::Ref(EntityArg::Id(lhs_eid)),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":proof/rhs-eid",
            TxVal::Ref(EntityArg::Id(rhs_eid)),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":proof/steps",
            TxVal::Int(proofs.steps.len() as i64),
        );
        tx.push_assert(EntityArg::Temp(tmp), ":proof/verified", TxVal::Bool(true));
        self.db.transact(tx)?;
        Ok((lhs_hash, rhs_hash))
    }

    pub fn query_proved_eq(&self, lhs_hash: &[u8; 32]) -> Result<Vec<[u8; 32]>, LatticeStoreError> {
        let a_lhs = self
            .db
            .attr_id(":proof/lhs-hash")
            .ok_or(LatticeStoreError::NotFound)?;
        let a_rhs = self
            .db
            .attr_id(":proof/rhs-hash")
            .ok_or(LatticeStoreError::NotFound)?;
        let k = encode_bytes_key16(RANK_BIN, lhs_hash);
        let mut out = Vec::new();
        for ent in self.db.scan_ave_range(a_lhs, &k, &k)? {
            if let Some(bytes) = self.read_bin_val(ent.v) {
                if bytes.as_slice() == lhs_hash {
                    for re in self.db.scan_eav(ent.e, Some(a_rhs))? {
                        if let Some(rb) = self.read_bin_val(re.v) {
                            if rb.len() == 32 {
                                let mut arr = [0u8; 32];
                                arr.copy_from_slice(&rb);
                                out.push(arr);
                            }
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    pub fn hash_term(pool: &TermPool, id: u32) -> Result<[u8; 32], LatticeStoreError> {
        Ok(hash_term_blake3(pool, id)?)
    }

    fn read_str_val(&self, raw: u64) -> Option<String> {
        self.read_bin_val(raw)
            .and_then(|b| String::from_utf8(b).ok())
    }

    /// Content-addresses `pool[id]` and binds `name -> digest` in SlateDB (Unison-style).
    pub fn define_name(
        &mut self,
        name: &str,
        pool: &TermPool,
        id: u32,
    ) -> Result<[u8; 32], LatticeStoreError> {
        let digest = self.put_term(pool, id)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(EntityArg::Temp(tmp), ":name/sym", TxVal::Str(name.to_string()));
        tx.push_assert(EntityArg::Temp(tmp), ":name/hash", TxVal::Bin(digest.to_vec()));
        self.db.transact(tx)?;
        Ok(digest)
    }

    /// Resolves a named definition into `out_pool`, returning `(digest, term_id)`.
    pub fn resolve_name(
        &self,
        name: &str,
        out_pool: &mut TermPool,
    ) -> Result<Option<([u8; 32], u32)>, LatticeStoreError> {
        let Some(eid) = self.find_eid_by_str_attr(":name/sym", name)? else {
            return Ok(None);
        };
        let a_hash = self.db.attr_id(":name/hash").ok_or(LatticeStoreError::NotFound)?;
        for he in self.db.scan_eav(eid, Some(a_hash))? {
            if let Some(hb) = self.read_bin_val(he.v) {
                if hb.len() == 32 {
                    let mut digest = [0u8; 32];
                    digest.copy_from_slice(&hb);
                    let tid = self.get_term(&digest, out_pool)?;
                    return Ok(Some((digest, tid)));
                }
            }
        }
        Ok(None)
    }

    /// Resolves a hex hash prefix (like Unison `#abcd...`) against stored `:term/hash` entries
    /// using an indexed `CollationKey16` range scan when at least 2 hex characters are given.
    pub fn resolve_hash_prefix(
        &self,
        hex_prefix: &str,
        out_pool: &mut TermPool,
    ) -> Result<Option<([u8; 32], u32)>, LatticeStoreError> {
        let a_hash = self.db.attr_id(":term/hash").ok_or(LatticeStoreError::NotFound)?;
        let prefix_lower = hex_prefix.to_ascii_lowercase();
        let entries = if prefix_lower.len() >= 2 && prefix_lower.is_ascii() {
            let full_bytes = (prefix_lower.len() / 2).min(14);
            let mut lo_buf = [0u8; 14];
            let mut hi_buf = [0xFFu8; 14];
            let mut ok = true;
            for i in 0..full_bytes {
                match u8::from_str_radix(&prefix_lower[2 * i..2 * i + 2], 16) {
                    Ok(b) => {
                        lo_buf[i] = b;
                        hi_buf[i] = b;
                    }
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && prefix_lower.len() % 2 == 1 && full_bytes < 14 {
                if let Ok(nib) =
                    u8::from_str_radix(&prefix_lower[2 * full_bytes..2 * full_bytes + 1], 16)
                {
                    lo_buf[full_bytes] = nib << 4;
                    hi_buf[full_bytes] = (nib << 4) | 0x0F;
                } else {
                    ok = false;
                }
            }
            if ok {
                let mut lo_k = [0u8; 16];
                let mut hi_k = [0u8; 16];
                lo_k[0] = RANK_BIN;
                lo_k[1..15].copy_from_slice(&lo_buf);
                lo_k[15] = 0;
                hi_k[0] = RANK_BIN;
                hi_k[1..15].copy_from_slice(&hi_buf);
                hi_k[15] = 15;
                self.db.scan_ave_range(
                    a_hash,
                    &CollationKey16 { bytes: lo_k },
                    &CollationKey16 { bytes: hi_k },
                )?
            } else {
                return Ok(None);
            }
        } else {
            self.db.scan_ave_attr(a_hash)?
        };

        let mut found: Option<[u8; 32]> = None;
        for ent in entries {
            if let Some(bytes) = self.read_bin_val(ent.v) {
                if bytes.len() == 32 {
                    let mut hex = String::with_capacity(64);
                    for b in &bytes {
                        use std::fmt::Write;
                        let _ = write!(&mut hex, "{:02x}", b);
                    }
                    if hex.starts_with(&prefix_lower) {
                        if found.is_some() {
                            return Err(LatticeStoreError::CorruptEntry);
                        }
                        let mut arr = [0u8; 32];
                        arr.copy_from_slice(&bytes);
                        found = Some(arr);
                    }
                }
            }
        }
        match found {
            Some(d) => Ok(Some((d, self.get_term(&d, out_pool)?))),
            None => Ok(None),
        }
    }

    /// Persists an equational rewrite rule `lhs = rhs` under `rule_name`.
    pub fn put_rule(
        &mut self,
        rule_name: &str,
        pool: &TermPool,
        lhs_id: u32,
        rhs_id: u32,
    ) -> Result<([u8; 32], [u8; 32]), LatticeStoreError> {
        let lhs_hash = self.put_term(pool, lhs_id)?;
        let rhs_hash = self.put_term(pool, rhs_id)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":rule/name",
            TxVal::Str(rule_name.to_string()),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":rule/lhs-hash",
            TxVal::Bin(lhs_hash.to_vec()),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":rule/rhs-hash",
            TxVal::Bin(rhs_hash.to_vec()),
        );
        self.db.transact(tx)?;
        Ok((lhs_hash, rhs_hash))
    }

    /// Loads all persisted rules into `out_book` (sharing `out_book.pool` or `pool`).
    pub fn load_rules(&self, out_pool: &mut TermPool) -> Result<Vec<(String, u32, u32)>, LatticeStoreError> {
        let a_name = self.db.attr_id(":rule/name").ok_or(LatticeStoreError::NotFound)?;
        let a_lhs = self
            .db
            .attr_id(":rule/lhs-hash")
            .ok_or(LatticeStoreError::NotFound)?;
        let a_rhs = self
            .db
            .attr_id(":rule/rhs-hash")
            .ok_or(LatticeStoreError::NotFound)?;
        let mut out = Vec::new();
        for ent in self.db.scan_ave_attr(a_name)? {
            let Some(name) = self.read_str_val(ent.v) else {
                continue;
            };
            let lhs_b = self
                .db
                .scan_eav(ent.e, Some(a_lhs))?
                .into_iter()
                .next()
                .and_then(|e| self.read_bin_val(e.v));
            let rhs_b = self
                .db
                .scan_eav(ent.e, Some(a_rhs))?
                .into_iter()
                .next()
                .and_then(|e| self.read_bin_val(e.v));
            if let (Some(lb), Some(rb)) = (lhs_b, rhs_b) {
                if lb.len() == 32 && rb.len() == 32 {
                    let mut lh = [0u8; 32];
                    let mut rh = [0u8; 32];
                    lh.copy_from_slice(&lb);
                    rh.copy_from_slice(&rb);
                    let lhs_tid = self.get_term(&lh, out_pool)?;
                    let rhs_tid = self.get_term(&rh, out_pool)?;
                    out.push((name, lhs_tid, rhs_tid));
                }
            }
        }
        Ok(out)
    }

    /// Exports an `Arboricx`-style portable content-addressed bundle (`STRATA01` wire + optional
    /// Verus-checkable `ProofCert`) bounded by `max_nodes` and `max_bytes`.
    pub fn export_bundle(
        &self,
        name: &str,
        cert: Option<ProofCert>,
        max_nodes: usize,
        max_bytes: usize,
    ) -> Result<TermBundle, LatticeStoreError> {
        let mut tmp = TermPool::new();
        let Some((root_digest, tid)) = self.resolve_name(name, &mut tmp)? else {
            return Err(LatticeStoreError::NotFound);
        };
        if tmp.nodes.len() > max_nodes {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let (d, term_wire) = export_term_wire(&tmp, tid)?;
        if d != root_digest || term_wire.len() > max_bytes {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let bundle = TermBundle {
            name: name.to_string(),
            root_digest,
            term_wire,
            cert,
        };
        let encoded = bundle.to_bytes()?;
        if encoded.len() > max_bytes {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(bundle)
    }

    /// Imports a portable `TermBundle`, verifying:
    /// 1. `max_nodes` & `max_bytes` anti-bloat caps,
    /// 2. `STRATA01` canonical BLAKE3 Merkle digest,
    /// 3. Any attached `ProofCert` via the Verus-verified `verify_proof` kernel.
    pub fn import_bundle(
        &mut self,
        bundle: &TermBundle,
        rules: &RuleBook,
        max_nodes: usize,
        max_bytes: usize,
    ) -> Result<[u8; 32], LatticeStoreError> {
        if bundle.term_wire.len() > max_bytes || bundle.name.len() > 1024 {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let mut pool = TermPool::new();
        let max_arena_words = (max_bytes / 4).max(4096).min(u32::MAX as usize) as u32;
        let (digest, tid) = import_term_wire_bounded(
            &bundle.term_wire,
            &mut pool,
            max_nodes as u32,
            max_arena_words,
        )?;
        if digest != bundle.root_digest || pool.nodes.len() > max_nodes {
            return Err(LatticeStoreError::CorruptEntry);
        }
        if let Some(cert) = &bundle.cert {
            if cert.pool.nodes.len() > max_nodes
                || cert.proofs.steps.len() > max_nodes.saturating_mul(8)
                || !check_pool_wf(&cert.pool)
            {
                return Err(LatticeStoreError::CorruptEntry);
            }
            let (pl, pr) = verify_proof(rules, &cert.pool, &cert.proofs, cert.proof_root)?;
            if pl != cert.lhs_tid || pr != cert.rhs_tid {
                return Err(LatticeStoreError::CorruptEntry);
            }
            let lh = hash_term_blake3(&cert.pool, pl)?;
            let rh = hash_term_blake3(&cert.pool, pr)?;
            if lh != cert.lhs_digest || rh != cert.rhs_digest {
                return Err(LatticeStoreError::CorruptEntry);
            }
            if lh != bundle.root_digest && rh != bundle.root_digest {
                return Err(LatticeStoreError::CorruptEntry);
            }
            self.put_verified_proof(rules, &cert.pool, &cert.proofs, cert.proof_root)?;
        }
        self.define_name(&bundle.name, &pool, tid)
    }
}

/// Self-contained Verus-verifiable equivalence certificate bundled with a `TermBundle`.
#[derive(Clone, Debug)]
pub struct ProofCert {
    pub pool: TermPool,
    pub proofs: ProofPool,
    pub proof_root: u32,
    pub lhs_tid: u32,
    pub rhs_tid: u32,
    pub lhs_digest: [u8; 32],
    pub rhs_digest: [u8; 32],
}

impl ProofCert {
    pub fn build(
        rules: &RuleBook,
        pool: TermPool,
        proofs: ProofPool,
        proof_root: u32,
    ) -> Result<Self, LatticeStoreError> {
        let (lhs_tid, rhs_tid) = verify_proof(rules, &pool, &proofs, proof_root)?;
        let lhs_digest = hash_term_blake3(&pool, lhs_tid)?;
        let rhs_digest = hash_term_blake3(&pool, rhs_tid)?;
        Ok(Self {
            pool,
            proofs,
            proof_root,
            lhs_tid,
            rhs_tid,
            lhs_digest,
            rhs_digest,
        })
    }
}

/// Portable content-addressed bundle (`Arboricx`-style) over `STRATA01` + `ProofCert`.
#[derive(Clone, Debug)]
pub struct TermBundle {
    pub name: String,
    pub root_digest: [u8; 32],
    pub term_wire: Vec<u8>,
    pub cert: Option<ProofCert>,
}

const BUNDLE_MAGIC: &[u8; 8] = b"LATBND01";

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn put_i64(out: &mut Vec<u8>, v: i64) {
    out.extend_from_slice(&v.to_le_bytes());
}
fn get_u32(b: &[u8], pos: &mut usize) -> Result<u32, LatticeStoreError> {
    if *pos + 4 > b.len() {
        return Err(LatticeStoreError::CorruptEntry);
    }
    let v = u32::from_le_bytes(b[*pos..*pos + 4].try_into().unwrap());
    *pos += 4;
    Ok(v)
}
fn get_i64(b: &[u8], pos: &mut usize) -> Result<i64, LatticeStoreError> {
    if *pos + 8 > b.len() {
        return Err(LatticeStoreError::CorruptEntry);
    }
    let v = i64::from_le_bytes(b[*pos..*pos + 8].try_into().unwrap());
    *pos += 8;
    Ok(v)
}
fn get_bytes<'a>(b: &'a [u8], pos: &mut usize, len: usize) -> Result<&'a [u8], LatticeStoreError> {
    if *pos + len > b.len() {
        return Err(LatticeStoreError::CorruptEntry);
    }
    let slice = &b[*pos..*pos + len];
    *pos += len;
    Ok(slice)
}

impl TermBundle {
    pub fn to_bytes(&self) -> Result<Vec<u8>, LatticeStoreError> {
        let mut out = Vec::new();
        out.extend_from_slice(BUNDLE_MAGIC);
        put_u32(&mut out, self.name.len() as u32);
        out.extend_from_slice(self.name.as_bytes());
        out.extend_from_slice(&self.root_digest);
        put_u32(&mut out, self.term_wire.len() as u32);
        out.extend_from_slice(&self.term_wire);
        match &self.cert {
            None => out.push(0),
            Some(c) => {
                out.push(1);
                put_u32(&mut out, c.proof_root);
                put_u32(&mut out, c.lhs_tid);
                put_u32(&mut out, c.rhs_tid);
                out.extend_from_slice(&c.lhs_digest);
                out.extend_from_slice(&c.rhs_digest);
                put_u32(&mut out, c.pool.nodes.len() as u32);
                for n in &c.pool.nodes {
                    match *n {
                        TermNode::ConstI64 { val } => {
                            out.push(0);
                            put_i64(&mut out, val);
                        }
                        TermNode::ConstSym { sym } => {
                            out.push(1);
                            put_u32(&mut out, sym);
                        }
                        TermNode::BVar { idx } => {
                            out.push(2);
                            put_u32(&mut out, idx);
                        }
                        TermNode::Meta { id } => {
                            out.push(3);
                            put_u32(&mut out, id);
                        }
                        TermNode::Op {
                            dialect,
                            op,
                            bind_mask,
                            args_start,
                            args_len,
                        } => {
                            out.push(4);
                            put_u32(&mut out, dialect);
                            put_u32(&mut out, op);
                            put_u32(&mut out, bind_mask);
                            put_u32(&mut out, args_start);
                            put_u32(&mut out, args_len);
                        }
                        TermNode::Ref { hash_idx } => {
                            out.push(5);
                            put_u32(&mut out, hash_idx);
                        }
                        TermNode::CycleRef { member_idx } => {
                            out.push(6);
                            put_u32(&mut out, member_idx);
                        }
                    }
                }
                put_u32(&mut out, c.pool.args.len() as u32);
                for &a in &c.pool.args {
                    put_u32(&mut out, a);
                }
                put_u32(&mut out, c.pool.hashes.len() as u32);
                for h in &c.pool.hashes {
                    out.extend_from_slice(h);
                }
                put_u32(&mut out, c.proofs.steps.len() as u32);
                for s in &c.proofs.steps {
                    match *s {
                        ProofStep::Refl { term } => {
                            out.push(0);
                            put_u32(&mut out, term);
                        }
                        ProofStep::Symm { sub } => {
                            out.push(1);
                            put_u32(&mut out, sub);
                        }
                        ProofStep::Trans { left, right } => {
                            out.push(2);
                            put_u32(&mut out, left);
                            put_u32(&mut out, right);
                        }
                        ProofStep::Cong {
                            dialect,
                            op,
                            bind_mask,
                            steps_start,
                            steps_len,
                            lhs_op,
                            rhs_op,
                        } => {
                            out.push(3);
                            put_u32(&mut out, dialect);
                            put_u32(&mut out, op);
                            put_u32(&mut out, bind_mask);
                            put_u32(&mut out, steps_start);
                            put_u32(&mut out, steps_len);
                            put_u32(&mut out, lhs_op);
                            put_u32(&mut out, rhs_op);
                        }
                        ProofStep::AxiomInst {
                            rule_id,
                            env_start,
                            env_len,
                            lhs_id,
                            rhs_id,
                        } => {
                            out.push(4);
                            put_u32(&mut out, rule_id);
                            put_u32(&mut out, env_start);
                            put_u32(&mut out, env_len);
                            put_u32(&mut out, lhs_id);
                            put_u32(&mut out, rhs_id);
                        }
                        ProofStep::BetaReduce { lam_app, out_id } => {
                            out.push(5);
                            put_u32(&mut out, lam_app);
                            put_u32(&mut out, out_id);
                        }
                        ProofStep::ConstFold { lhs_id, rhs_id } => {
                            out.push(6);
                            put_u32(&mut out, lhs_id);
                            put_u32(&mut out, rhs_id);
                        }
                        ProofStep::TreeReduce { lhs_id, rhs_id } => {
                            out.push(7);
                            put_u32(&mut out, lhs_id);
                            put_u32(&mut out, rhs_id);
                        }
                        ProofStep::CapReduce { lhs_id, rhs_id } => {
                            out.push(8);
                            put_u32(&mut out, lhs_id);
                            put_u32(&mut out, rhs_id);
                        }
                        ProofStep::TriageReduce { lhs_id, rhs_id } => {
                            out.push(9);
                            put_u32(&mut out, lhs_id);
                            put_u32(&mut out, rhs_id);
                        }
                    }
                }
                put_u32(&mut out, c.proofs.sub_steps.len() as u32);
                for &ss in &c.proofs.sub_steps {
                    put_u32(&mut out, ss);
                }
                put_u32(&mut out, c.proofs.env_args.len() as u32);
                for &(k, v) in &c.proofs.env_args {
                    put_u32(&mut out, k);
                    put_u32(&mut out, v);
                }
            }
        }
        Ok(out)
    }

    pub fn from_bytes(
        bytes: &[u8],
        max_nodes: usize,
        max_bytes: usize,
    ) -> Result<Self, LatticeStoreError> {
        if bytes.len() > max_bytes || bytes.len() < 8 || &bytes[0..8] != BUNDLE_MAGIC {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let mut pos = 8usize;
        let name_len = get_u32(bytes, &mut pos)? as usize;
        if name_len > 1024 {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let name_b = get_bytes(bytes, &mut pos, name_len)?;
        let name = String::from_utf8(name_b.to_vec()).map_err(|_| LatticeStoreError::CorruptEntry)?;
        let rd_slice = get_bytes(bytes, &mut pos, 32)?;
        let mut root_digest = [0u8; 32];
        root_digest.copy_from_slice(rd_slice);
        let wire_len = get_u32(bytes, &mut pos)? as usize;
        if wire_len > max_bytes {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let term_wire = get_bytes(bytes, &mut pos, wire_len)?.to_vec();
        let has_cert = *get_bytes(bytes, &mut pos, 1)?.first().unwrap();
        let cert = if has_cert == 0 {
            None
        } else if has_cert == 1 {
            let proof_root = get_u32(bytes, &mut pos)?;
            let lhs_tid = get_u32(bytes, &mut pos)?;
            let rhs_tid = get_u32(bytes, &mut pos)?;
            let mut lhs_digest = [0u8; 32];
            lhs_digest.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
            let mut rhs_digest = [0u8; 32];
            rhs_digest.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);

            let n_nodes = get_u32(bytes, &mut pos)? as usize;
            if n_nodes > max_nodes {
                return Err(LatticeStoreError::CorruptEntry);
            }
            let mut pool = TermPool::new();
            pool.nodes.reserve(n_nodes);
            for _ in 0..n_nodes {
                let tag = *get_bytes(bytes, &mut pos, 1)?.first().unwrap();
                let node = match tag {
                    0 => TermNode::ConstI64 {
                        val: get_i64(bytes, &mut pos)?,
                    },
                    1 => TermNode::ConstSym {
                        sym: get_u32(bytes, &mut pos)?,
                    },
                    2 => TermNode::BVar {
                        idx: get_u32(bytes, &mut pos)?,
                    },
                    3 => TermNode::Meta {
                        id: get_u32(bytes, &mut pos)?,
                    },
                    4 => TermNode::Op {
                        dialect: get_u32(bytes, &mut pos)?,
                        op: get_u32(bytes, &mut pos)?,
                        bind_mask: get_u32(bytes, &mut pos)?,
                        args_start: get_u32(bytes, &mut pos)?,
                        args_len: get_u32(bytes, &mut pos)?,
                    },
                    5 => TermNode::Ref {
                        hash_idx: get_u32(bytes, &mut pos)?,
                    },
                    6 => TermNode::CycleRef {
                        member_idx: get_u32(bytes, &mut pos)?,
                    },
                    _ => return Err(LatticeStoreError::CorruptEntry),
                };
                pool.nodes.push(node);
            }
            let n_args = get_u32(bytes, &mut pos)? as usize;
            if n_args > max_nodes.saturating_mul(8) {
                return Err(LatticeStoreError::CorruptEntry);
            }
            pool.args.reserve(n_args);
            for _ in 0..n_args {
                pool.args.push(get_u32(bytes, &mut pos)?);
            }
            let n_hashes = get_u32(bytes, &mut pos)? as usize;
            if n_hashes > max_nodes {
                return Err(LatticeStoreError::CorruptEntry);
            }
            pool.hashes.reserve(n_hashes);
            for _ in 0..n_hashes {
                let mut h = [0u8; 32];
                h.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
                pool.hashes.push(h);
            }

            let n_steps = get_u32(bytes, &mut pos)? as usize;
            if n_steps > max_nodes.saturating_mul(8) {
                return Err(LatticeStoreError::CorruptEntry);
            }
            let mut proofs = ProofPool {
                steps: Vec::with_capacity(n_steps),
                sub_steps: Vec::new(),
                env_args: Vec::new(),
            };
            for _ in 0..n_steps {
                let tag = *get_bytes(bytes, &mut pos, 1)?.first().unwrap();
                let step = match tag {
                    0 => ProofStep::Refl {
                        term: get_u32(bytes, &mut pos)?,
                    },
                    1 => ProofStep::Symm {
                        sub: get_u32(bytes, &mut pos)?,
                    },
                    2 => ProofStep::Trans {
                        left: get_u32(bytes, &mut pos)?,
                        right: get_u32(bytes, &mut pos)?,
                    },
                    3 => ProofStep::Cong {
                        dialect: get_u32(bytes, &mut pos)?,
                        op: get_u32(bytes, &mut pos)?,
                        bind_mask: get_u32(bytes, &mut pos)?,
                        steps_start: get_u32(bytes, &mut pos)?,
                        steps_len: get_u32(bytes, &mut pos)?,
                        lhs_op: get_u32(bytes, &mut pos)?,
                        rhs_op: get_u32(bytes, &mut pos)?,
                    },
                    4 => ProofStep::AxiomInst {
                        rule_id: get_u32(bytes, &mut pos)?,
                        env_start: get_u32(bytes, &mut pos)?,
                        env_len: get_u32(bytes, &mut pos)?,
                        lhs_id: get_u32(bytes, &mut pos)?,
                        rhs_id: get_u32(bytes, &mut pos)?,
                    },
                    5 => ProofStep::BetaReduce {
                        lam_app: get_u32(bytes, &mut pos)?,
                        out_id: get_u32(bytes, &mut pos)?,
                    },
                    6 => ProofStep::ConstFold {
                        lhs_id: get_u32(bytes, &mut pos)?,
                        rhs_id: get_u32(bytes, &mut pos)?,
                    },
                    7 => ProofStep::TreeReduce {
                        lhs_id: get_u32(bytes, &mut pos)?,
                        rhs_id: get_u32(bytes, &mut pos)?,
                    },
                    8 => ProofStep::CapReduce {
                        lhs_id: get_u32(bytes, &mut pos)?,
                        rhs_id: get_u32(bytes, &mut pos)?,
                    },
                    9 => ProofStep::TriageReduce {
                        lhs_id: get_u32(bytes, &mut pos)?,
                        rhs_id: get_u32(bytes, &mut pos)?,
                    },
                    _ => return Err(LatticeStoreError::CorruptEntry),
                };
                proofs.steps.push(step);
            }
            let n_sub = get_u32(bytes, &mut pos)? as usize;
            if n_sub > max_nodes.saturating_mul(16) {
                return Err(LatticeStoreError::CorruptEntry);
            }
            proofs.sub_steps.reserve(n_sub);
            for _ in 0..n_sub {
                proofs.sub_steps.push(get_u32(bytes, &mut pos)?);
            }
            let n_env = get_u32(bytes, &mut pos)? as usize;
            if n_env > max_nodes.saturating_mul(8) {
                return Err(LatticeStoreError::CorruptEntry);
            }
            proofs.env_args.reserve(n_env);
            for _ in 0..n_env {
                let k = get_u32(bytes, &mut pos)?;
                let v = get_u32(bytes, &mut pos)?;
                proofs.env_args.push((k, v));
            }
            if !check_pool_wf(&pool) {
                return Err(LatticeStoreError::CorruptEntry);
            }
            Some(ProofCert {
                pool,
                proofs,
                proof_root,
                lhs_tid,
                rhs_tid,
                lhs_digest,
                rhs_digest,
            })
        } else {
            return Err(LatticeStoreError::CorruptEntry);
        };
        if pos != bytes.len() {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(Self {
            name,
            root_digest,
            term_wire,
            cert,
        })
    }
}

// ============================================================================
// Phase L4d: Unison-Style Content-Addressed VCS & Artifact Cache on `slate`
// ============================================================================

/// Immutable content-addressed Unison-style namespace mapping human names to 32-byte
/// BLAKE3 term, type, and proof digests.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Namespace {
    pub terms: BTreeMap<String, [u8; 32]>,
    pub types: BTreeMap<String, [u8; 32]>,
    pub proofs: BTreeMap<String, [u8; 32]>,
}

/// A single term replacement inside a Proof-Carrying Patch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchEdit {
    pub new_hash: [u8; 32],
    /// Optional `(lhs_hash, rhs_hash)` verified proof reference connecting `old_hash ≡ new_hash`.
    pub proof_lhs_rhs: Option<([u8; 32], [u8; 32])>,
}

/// Proof-Carrying Patch mapping `old_term_hash -> PatchEdit`.
///
/// When `require_verified_proof = true`, `LatticeStore::apply_patch` checks that every
/// edit has a verified proof in `slate` connecting `old_hash ≡ new_hash` before
/// auto-propagating `TermNode::Ref` rewrites across dependent definitions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Patch {
    pub edits: BTreeMap<[u8; 32], PatchEdit>,
}

/// Immutable Causal history node (content-addressed commit DAG).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Causal {
    pub ns_hash: [u8; 32],
    pub parents: Vec<[u8; 32]>,
    pub patch_hash: Option<[u8; 32]>,
    pub message: String,
}

/// A 3-way namespace merge conflict on a single name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeConflict {
    pub kind: &'static str,
    pub name: String,
    pub base: Option<[u8; 32]>,
    pub ours: Option<[u8; 32]>,
    pub theirs: Option<[u8; 32]>,
}

/// Outcome of a 3-way branch merge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeResult {
    pub merged: Namespace,
    pub conflicts: Vec<MergeConflict>,
    /// Populated when `conflicts.is_empty()` and the merge commit was persisted & advanced.
    pub causal_hash: Option<[u8; 32]>,
}

const NS_MAGIC: &[u8; 8] = b"LATNS001";
const PATCH_MAGIC: &[u8; 8] = b"LATPT001";
const CAUSAL_MAGIC: &[u8; 8] = b"LATCS001";

fn hash_canonical_blob(tag: &[u8], wire: &[u8]) -> Result<[u8; 32], LatticeStoreError> {
    let mut store = StrataStore::new();
    let t = store
        .bin(tag)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    let w = store
        .bin(wire)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    let rec = store
        .record_new(&[(b"t", t), (b"w", w)])
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    store
        .merkle_hash(rec)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))
}

fn put_name_map(out: &mut Vec<u8>, map: &BTreeMap<String, [u8; 32]>) {
    put_u32(out, map.len() as u32);
    for (k, v) in map {
        put_u32(out, k.len() as u32);
        out.extend_from_slice(k.as_bytes());
        out.extend_from_slice(v);
    }
}

fn get_name_map(
    bytes: &[u8],
    pos: &mut usize,
) -> Result<BTreeMap<String, [u8; 32]>, LatticeStoreError> {
    let n = get_u32(bytes, pos)? as usize;
    let mut map = BTreeMap::new();
    for _ in 0..n {
        let len = get_u32(bytes, pos)? as usize;
        let kb = get_bytes(bytes, pos, len)?;
        let k = String::from_utf8(kb.to_vec()).map_err(|_| LatticeStoreError::CorruptEntry)?;
        let mut h = [0u8; 32];
        h.copy_from_slice(get_bytes(bytes, pos, 32)?);
        map.insert(k, h);
    }
    Ok(map)
}

impl Namespace {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(NS_MAGIC);
        put_name_map(&mut out, &self.terms);
        put_name_map(&mut out, &self.types);
        put_name_map(&mut out, &self.proofs);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LatticeStoreError> {
        if bytes.len() < 8 || &bytes[0..8] != NS_MAGIC {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let mut pos = 8usize;
        let terms = get_name_map(bytes, &mut pos)?;
        let types = get_name_map(bytes, &mut pos)?;
        let proofs = get_name_map(bytes, &mut pos)?;
        if pos != bytes.len() {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(Self {
            terms,
            types,
            proofs,
        })
    }

    pub fn content_hash(&self) -> Result<[u8; 32], LatticeStoreError> {
        hash_canonical_blob(NS_MAGIC, &self.to_bytes())
    }
}

impl Patch {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert_edit(
        &mut self,
        old_hash: [u8; 32],
        new_hash: [u8; 32],
        proof_lhs_rhs: Option<([u8; 32], [u8; 32])>,
    ) {
        self.edits.insert(
            old_hash,
            PatchEdit {
                new_hash,
                proof_lhs_rhs,
            },
        );
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(PATCH_MAGIC);
        put_u32(&mut out, self.edits.len() as u32);
        for (old_h, edit) in &self.edits {
            out.extend_from_slice(old_h);
            out.extend_from_slice(&edit.new_hash);
            match edit.proof_lhs_rhs {
                None => out.push(0),
                Some((l, r)) => {
                    out.push(1);
                    out.extend_from_slice(&l);
                    out.extend_from_slice(&r);
                }
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LatticeStoreError> {
        if bytes.len() < 8 || &bytes[0..8] != PATCH_MAGIC {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let mut pos = 8usize;
        let n = get_u32(bytes, &mut pos)? as usize;
        let mut edits = BTreeMap::new();
        for _ in 0..n {
            let mut old_h = [0u8; 32];
            old_h.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
            let mut new_h = [0u8; 32];
            new_h.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
            let has_p = *get_bytes(bytes, &mut pos, 1)?.first().unwrap();
            let proof_lhs_rhs = match has_p {
                0 => None,
                1 => {
                    let mut l = [0u8; 32];
                    l.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
                    let mut r = [0u8; 32];
                    r.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
                    Some((l, r))
                }
                _ => return Err(LatticeStoreError::CorruptEntry),
            };
            edits.insert(
                old_h,
                PatchEdit {
                    new_hash: new_h,
                    proof_lhs_rhs,
                },
            );
        }
        if pos != bytes.len() {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(Self { edits })
    }

    pub fn content_hash(&self) -> Result<[u8; 32], LatticeStoreError> {
        hash_canonical_blob(PATCH_MAGIC, &self.to_bytes())
    }
}

impl Causal {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(CAUSAL_MAGIC);
        out.extend_from_slice(&self.ns_hash);
        put_u32(&mut out, self.parents.len() as u32);
        for p in &self.parents {
            out.extend_from_slice(p);
        }
        match self.patch_hash {
            None => out.push(0),
            Some(ph) => {
                out.push(1);
                out.extend_from_slice(&ph);
            }
        }
        put_u32(&mut out, self.message.len() as u32);
        out.extend_from_slice(self.message.as_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, LatticeStoreError> {
        if bytes.len() < 8 || &bytes[0..8] != CAUSAL_MAGIC {
            return Err(LatticeStoreError::CorruptEntry);
        }
        let mut pos = 8usize;
        let mut ns_hash = [0u8; 32];
        ns_hash.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
        let n_parents = get_u32(bytes, &mut pos)? as usize;
        let mut parents = Vec::with_capacity(n_parents);
        for _ in 0..n_parents {
            let mut p = [0u8; 32];
            p.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
            parents.push(p);
        }
        let has_patch = *get_bytes(bytes, &mut pos, 1)?.first().unwrap();
        let patch_hash = match has_patch {
            0 => None,
            1 => {
                let mut ph = [0u8; 32];
                ph.copy_from_slice(get_bytes(bytes, &mut pos, 32)?);
                Some(ph)
            }
            _ => return Err(LatticeStoreError::CorruptEntry),
        };
        let msg_len = get_u32(bytes, &mut pos)? as usize;
        let msg_b = get_bytes(bytes, &mut pos, msg_len)?;
        let message =
            String::from_utf8(msg_b.to_vec()).map_err(|_| LatticeStoreError::CorruptEntry)?;
        if pos != bytes.len() {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Ok(Self {
            ns_hash,
            parents,
            patch_hash,
            message,
        })
    }

    pub fn content_hash(&self) -> Result<[u8; 32], LatticeStoreError> {
        hash_canonical_blob(CAUSAL_MAGIC, &self.to_bytes())
    }
}

fn merge_name_maps(
    kind: &'static str,
    base: &BTreeMap<String, [u8; 32]>,
    ours: &BTreeMap<String, [u8; 32]>,
    theirs: &BTreeMap<String, [u8; 32]>,
    conflicts: &mut Vec<MergeConflict>,
) -> BTreeMap<String, [u8; 32]> {
    let mut keys = BTreeSet::new();
    for k in base.keys().chain(ours.keys()).chain(theirs.keys()) {
        keys.insert(k.clone());
    }
    let mut out = BTreeMap::new();
    for k in keys {
        let b = base.get(&k).copied();
        let o = ours.get(&k).copied();
        let t = theirs.get(&k).copied();
        if o == t {
            if let Some(h) = o {
                out.insert(k, h);
            }
        } else if o == b {
            if let Some(h) = t {
                out.insert(k, h);
            }
        } else if t == b {
            if let Some(h) = o {
                out.insert(k, h);
            }
        } else {
            // Both sides diverged from base differently.
            if let Some(h) = o {
                out.insert(k.clone(), h);
            }
            conflicts.push(MergeConflict {
                kind,
                name: k,
                base: b,
                ours: o,
                theirs: t,
            });
        }
    }
    out
}

/// Computes the canonical 32-byte artifact cache key for `(term_hash, target_arch, opt_level)`.
pub fn artifact_cache_key(
    term_hash: &[u8; 32],
    target_arch: &str,
    opt_level: u8,
) -> Result<[u8; 32], LatticeStoreError> {
    let mut store = StrataStore::new();
    let h = store
        .bin(term_hash)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    let a = store
        .bin(target_arch.as_bytes())
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    let o = store
        .int(opt_level as i64)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    let rec = store
        .record_new(&[(b"h", h), (b"a", a), (b"o", o)])
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))?;
    store
        .merkle_hash(rec)
        .ok_or(LatticeStoreError::Codec(StrataCodecError::StrataAllocFailed))
}

impl<S: slate::Storage> LatticeStore<S> {
    /// Persists an immutable content-addressed `Namespace` and returns its BLAKE3 hash.
    pub fn put_namespace(&mut self, ns: &Namespace) -> Result<[u8; 32], LatticeStoreError> {
        let wire = ns.to_bytes();
        let hash = hash_canonical_blob(NS_MAGIC, &wire)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(EntityArg::Temp(tmp), ":ns/hash", TxVal::Bin(hash.to_vec()));
        tx.push_assert(EntityArg::Temp(tmp), ":ns/wire", TxVal::Bin(wire));
        self.db.transact(tx)?;
        Ok(hash)
    }

    pub fn get_namespace(&self, hash: &[u8; 32]) -> Result<Namespace, LatticeStoreError> {
        let eid = self
            .find_eid_by_bin_attr(":ns/hash", hash)?
            .ok_or(LatticeStoreError::NotFound)?;
        let a_wire = self.db.attr_id(":ns/wire").ok_or(LatticeStoreError::NotFound)?;
        let entries = self.db.scan_eav(eid, Some(a_wire))?;
        let ent = entries.first().ok_or(LatticeStoreError::NotFound)?;
        let wire = self
            .read_bin_val(ent.v)
            .ok_or(LatticeStoreError::CorruptEntry)?;
        if &hash_canonical_blob(NS_MAGIC, &wire)? != hash {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Namespace::from_bytes(&wire)
    }

    /// Persists an immutable content-addressed `Patch` and returns its BLAKE3 hash.
    pub fn put_patch(&mut self, patch: &Patch) -> Result<[u8; 32], LatticeStoreError> {
        let wire = patch.to_bytes();
        let hash = hash_canonical_blob(PATCH_MAGIC, &wire)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(EntityArg::Temp(tmp), ":patch/hash", TxVal::Bin(hash.to_vec()));
        tx.push_assert(EntityArg::Temp(tmp), ":patch/wire", TxVal::Bin(wire));
        self.db.transact(tx)?;
        Ok(hash)
    }

    pub fn get_patch(&self, hash: &[u8; 32]) -> Result<Patch, LatticeStoreError> {
        let eid = self
            .find_eid_by_bin_attr(":patch/hash", hash)?
            .ok_or(LatticeStoreError::NotFound)?;
        let a_wire = self
            .db
            .attr_id(":patch/wire")
            .ok_or(LatticeStoreError::NotFound)?;
        let entries = self.db.scan_eav(eid, Some(a_wire))?;
        let ent = entries.first().ok_or(LatticeStoreError::NotFound)?;
        let wire = self
            .read_bin_val(ent.v)
            .ok_or(LatticeStoreError::CorruptEntry)?;
        if &hash_canonical_blob(PATCH_MAGIC, &wire)? != hash {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Patch::from_bytes(&wire)
    }

    /// Returns `true` if a verified proof in `slate` connects `a ≡ b` (in either direction).
    pub fn has_verified_equiv(&self, a: &[u8; 32], b: &[u8; 32]) -> Result<bool, LatticeStoreError> {
        if a == b {
            return Ok(true);
        }
        if self.query_proved_eq(a)?.iter().any(|h| h == b) {
            return Ok(true);
        }
        if self.query_proved_eq(b)?.iter().any(|h| h == a) {
            return Ok(true);
        }
        Ok(false)
    }

    /// Applies a `Patch` to `ns`, propagating `TermNode::Ref` rewrites across dependent
    /// terms in `ns` until fixed point.
    ///
    /// When `require_verified_proof == true`, every edit `(old_hash -> new_hash)` in `patch`
    /// MUST have a verified equivalence proof persisted in `slate` (checked via `has_verified_equiv`),
    /// otherwise `Err(LatticeStoreError::UnverifiedPatchEdit)` is returned.
    ///
    /// Returns `(updated_namespace, propagated_changes)` where each change is `(name, old_hash, new_hash)`.
    pub fn apply_patch(
        &mut self,
        ns: &Namespace,
        patch: &Patch,
        require_verified_proof: bool,
    ) -> Result<(Namespace, Vec<(String, [u8; 32], [u8; 32])>), LatticeStoreError> {
        if require_verified_proof {
            for (old_h, edit) in &patch.edits {
                if !self.has_verified_equiv(old_h, &edit.new_hash)? {
                    return Err(LatticeStoreError::UnverifiedPatchEdit);
                }
            }
        }

        let mut rewrites: BTreeMap<[u8; 32], [u8; 32]> = patch
            .edits
            .iter()
            .map(|(old_h, edit)| (*old_h, edit.new_hash))
            .collect();

        let mut updated = ns.clone();
        let mut changes: Vec<(String, [u8; 32], [u8; 32])> = Vec::new();

        // Step 1: apply direct replacements in namespace term bindings.
        for (name, h) in updated.terms.iter_mut() {
            if let Some(&new_h) = rewrites.get(h) {
                if new_h != *h {
                    changes.push((name.clone(), *h, new_h));
                    *h = new_h;
                }
            }
        }

        // Step 2: fixed-point propagation of `TermNode::Ref` rewrites across dependent terms.
        let max_iters = updated.terms.len().saturating_add(1);
        for _ in 0..max_iters {
            let mut any_changed = false;
            let snapshot: Vec<(String, [u8; 32])> =
                updated.terms.iter().map(|(k, v)| (k.clone(), *v)).collect();
            for (name, cur_h) in snapshot {
                let mut src_pool = TermPool::new();
                let Ok(src_tid) = self.get_term(&cur_h, &mut src_pool) else {
                    continue;
                };
                let mut dst_pool = TermPool::new();
                let (new_tid, changed) =
                    rewrite_term_refs(&src_pool, src_tid, &rewrites, &mut dst_pool);
                if changed {
                    let new_h = self.put_term(&dst_pool, new_tid)?;
                    if new_h != cur_h {
                        updated.terms.insert(name.clone(), new_h);
                        rewrites.insert(cur_h, new_h);
                        changes.push((name, cur_h, new_h));
                        any_changed = true;
                    }
                }
            }
            if !any_changed {
                break;
            }
        }

        Ok((updated, changes))
    }

    /// Persists an immutable content-addressed `Causal` commit node and returns its BLAKE3 hash.
    pub fn put_causal(&mut self, causal: &Causal) -> Result<[u8; 32], LatticeStoreError> {
        let wire = causal.to_bytes();
        let hash = hash_canonical_blob(CAUSAL_MAGIC, &wire)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":causal/hash",
            TxVal::Bin(hash.to_vec()),
        );
        tx.push_assert(EntityArg::Temp(tmp), ":causal/wire", TxVal::Bin(wire));
        self.db.transact(tx)?;
        Ok(hash)
    }

    pub fn get_causal(&self, hash: &[u8; 32]) -> Result<Causal, LatticeStoreError> {
        let eid = self
            .find_eid_by_bin_attr(":causal/hash", hash)?
            .ok_or(LatticeStoreError::NotFound)?;
        let a_wire = self
            .db
            .attr_id(":causal/wire")
            .ok_or(LatticeStoreError::NotFound)?;
        let entries = self.db.scan_eav(eid, Some(a_wire))?;
        let ent = entries.first().ok_or(LatticeStoreError::NotFound)?;
        let wire = self
            .read_bin_val(ent.v)
            .ok_or(LatticeStoreError::CorruptEntry)?;
        if &hash_canonical_blob(CAUSAL_MAGIC, &wire)? != hash {
            return Err(LatticeStoreError::CorruptEntry);
        }
        Causal::from_bytes(&wire)
    }

    /// Creates or updates a mutable branch pointer (`:branch/name -> :branch/head`).
    pub fn set_branch_head(
        &mut self,
        branch: &str,
        causal_hash: [u8; 32],
    ) -> Result<(), LatticeStoreError> {
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":branch/name",
            TxVal::Str(branch.to_string()),
        );
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":branch/head",
            TxVal::Bin(causal_hash.to_vec()),
        );
        self.db.transact(tx)?;
        Ok(())
    }

    /// Reads the current Causal head hash of `branch`, if it exists.
    pub fn get_branch_head(&self, branch: &str) -> Result<Option<[u8; 32]>, LatticeStoreError> {
        let Some(eid) = self.find_eid_by_str_attr(":branch/name", branch)? else {
            return Ok(None);
        };
        let a_head = self
            .db
            .attr_id(":branch/head")
            .ok_or(LatticeStoreError::NotFound)?;
        for he in self.db.scan_eav(eid, Some(a_head))? {
            if let Some(hb) = self.read_bin_val(he.v) {
                if hb.len() == 32 {
                    let mut h = [0u8; 32];
                    h.copy_from_slice(&hb);
                    return Ok(Some(h));
                }
            }
        }
        Ok(None)
    }

    /// Commits `ns` (and optional `patch`) onto `branch`, creating a new `Causal` whose
    /// parent is the previous head of `branch` (if any), and advancing `branch`.
    pub fn commit_namespace(
        &mut self,
        branch: &str,
        ns: &Namespace,
        patch: Option<&Patch>,
        message: &str,
    ) -> Result<[u8; 32], LatticeStoreError> {
        let ns_hash = self.put_namespace(ns)?;
        let patch_hash = match patch {
            Some(p) => Some(self.put_patch(p)?),
            None => None,
        };
        let parents = match self.get_branch_head(branch)? {
            Some(prev) => vec![prev],
            None => Vec::new(),
        };
        let causal = Causal {
            ns_hash,
            parents,
            patch_hash,
            message: message.to_string(),
        };
        let ch = self.put_causal(&causal)?;
        self.set_branch_head(branch, ch)?;
        Ok(ch)
    }

    /// Loads the `Namespace` at the head of `branch`.
    pub fn get_branch_namespace(&self, branch: &str) -> Result<Option<Namespace>, LatticeStoreError> {
        let Some(head) = self.get_branch_head(branch)? else {
            return Ok(None);
        };
        let causal = self.get_causal(&head)?;
        Ok(Some(self.get_namespace(&causal.ns_hash)?))
    }

    /// Traverses the Causal history of `branch` in BFS order up to `max_commits`.
    pub fn branch_history(
        &self,
        branch: &str,
        max_commits: usize,
    ) -> Result<Vec<([u8; 32], Causal)>, LatticeStoreError> {
        let Some(head) = self.get_branch_head(branch)? else {
            return Ok(Vec::new());
        };
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::new();
        let mut out = Vec::new();
        queue.push_back(head);
        while let Some(ch) = queue.pop_front() {
            if out.len() >= max_commits || !seen.insert(ch) {
                continue;
            }
            let causal = self.get_causal(&ch)?;
            for &p in &causal.parents {
                if !seen.contains(&p) {
                    queue.push_back(p);
                }
            }
            out.push((ch, causal));
        }
        Ok(out)
    }

    /// Finds the nearest common ancestor (LCA) of two Causal hashes via BFS.
    fn find_lca(
        &self,
        a: [u8; 32],
        b: [u8; 32],
    ) -> Result<Option<[u8; 32]>, LatticeStoreError> {
        let mut anc_a = BTreeSet::new();
        let mut qa = VecDeque::new();
        qa.push_back(a);
        while let Some(cur) = qa.pop_front() {
            if !anc_a.insert(cur) {
                continue;
            }
            let c = self.get_causal(&cur)?;
            for &p in &c.parents {
                qa.push_back(p);
            }
        }

        let mut seen_b = BTreeSet::new();
        let mut qb = VecDeque::new();
        qb.push_back(b);
        while let Some(cur) = qb.pop_front() {
            if anc_a.contains(&cur) {
                return Ok(Some(cur));
            }
            if !seen_b.insert(cur) {
                continue;
            }
            let c = self.get_causal(&cur)?;
            for &p in &c.parents {
                qb.push_back(p);
            }
        }
        Ok(None)
    }

    /// Performs a 3-way namespace merge of `source_branch` into `target_branch`.
    ///
    /// If there are zero conflicts, persists a 2-parent merge `Causal` and advances
    /// `target_branch` to the new merge commit. If conflicts exist, returns them without
    /// modifying `target_branch`.
    pub fn merge_branch(
        &mut self,
        target_branch: &str,
        source_branch: &str,
        message: &str,
    ) -> Result<MergeResult, LatticeStoreError> {
        let ours_head = self
            .get_branch_head(target_branch)?
            .ok_or(LatticeStoreError::NotFound)?;
        let theirs_head = self
            .get_branch_head(source_branch)?
            .ok_or(LatticeStoreError::NotFound)?;

        let ours_ns = self.get_namespace(&self.get_causal(&ours_head)?.ns_hash)?;
        let theirs_ns = self.get_namespace(&self.get_causal(&theirs_head)?.ns_hash)?;
        let base_ns = match self.find_lca(ours_head, theirs_head)? {
            Some(lca_h) => self.get_namespace(&self.get_causal(&lca_h)?.ns_hash)?,
            None => Namespace::new(),
        };

        let mut conflicts = Vec::new();
        let merged = Namespace {
            terms: merge_name_maps(
                "term",
                &base_ns.terms,
                &ours_ns.terms,
                &theirs_ns.terms,
                &mut conflicts,
            ),
            types: merge_name_maps(
                "type",
                &base_ns.types,
                &ours_ns.types,
                &theirs_ns.types,
                &mut conflicts,
            ),
            proofs: merge_name_maps(
                "proof",
                &base_ns.proofs,
                &ours_ns.proofs,
                &theirs_ns.proofs,
                &mut conflicts,
            ),
        };

        if conflicts.is_empty() {
            let ns_hash = self.put_namespace(&merged)?;
            let causal = Causal {
                ns_hash,
                parents: vec![ours_head, theirs_head],
                patch_hash: None,
                message: message.to_string(),
            };
            let ch = self.put_causal(&causal)?;
            self.set_branch_head(target_branch, ch)?;
            Ok(MergeResult {
                merged,
                conflicts,
                causal_hash: Some(ch),
            })
        } else {
            Ok(MergeResult {
                merged,
                conflicts,
                causal_hash: None,
            })
        }
    }

    /// Stores a compiled machine-code artifact (and optional proof bytes) keyed by
    /// `(term_hash, target_arch, opt_level)` in the content-addressed artifact cache.
    pub fn put_cached_artifact(
        &mut self,
        term_hash: &[u8; 32],
        target_arch: &str,
        opt_level: u8,
        code: &[u8],
        proof_bytes: Option<&[u8]>,
    ) -> Result<[u8; 32], LatticeStoreError> {
        let key = artifact_cache_key(term_hash, target_arch, opt_level)?;
        let mut tx = TxBuilder::new();
        let tmp = -1;
        tx.push_assert(EntityArg::Temp(tmp), ":cache/key", TxVal::Bin(key.to_vec()));
        tx.push_assert(
            EntityArg::Temp(tmp),
            ":cache/code",
            TxVal::Bin(code.to_vec()),
        );
        if let Some(pb) = proof_bytes {
            tx.push_assert(
                EntityArg::Temp(tmp),
                ":cache/proof",
                TxVal::Bin(pb.to_vec()),
            );
        }
        self.db.transact(tx)?;
        Ok(key)
    }

    /// Looks up a cached compiled artifact for `(term_hash, target_arch, opt_level)`.
    pub fn get_cached_artifact(
        &self,
        term_hash: &[u8; 32],
        target_arch: &str,
        opt_level: u8,
    ) -> Result<Option<(Vec<u8>, Option<Vec<u8>>)>, LatticeStoreError> {
        let key = artifact_cache_key(term_hash, target_arch, opt_level)?;
        let Some(eid) = self.find_eid_by_bin_attr(":cache/key", &key)? else {
            return Ok(None);
        };
        let a_code = self
            .db
            .attr_id(":cache/code")
            .ok_or(LatticeStoreError::NotFound)?;
        let a_proof = self
            .db
            .attr_id(":cache/proof")
            .ok_or(LatticeStoreError::NotFound)?;
        let code = self
            .db
            .scan_eav(eid, Some(a_code))?
            .into_iter()
            .next()
            .and_then(|e| self.read_bin_val(e.v))
            .ok_or(LatticeStoreError::CorruptEntry)?;
        let proof = self
            .db
            .scan_eav(eid, Some(a_proof))?
            .into_iter()
            .next()
            .and_then(|e| self.read_bin_val(e.v));
        Ok(Some((code, proof)))
    }
}

