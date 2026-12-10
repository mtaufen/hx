use slate::{
    AttrSchema, Cardinality, EntityArg, MemStorage, SlateDb, SlateError, TxBuilder, TxVal,
    UniqueMode, ValueType,
};
use strata::strata::StrataRef;
use strata::val64::Val64;

use crate::dialect::{export_term_wire, hash_term_blake3, import_term_wire, StrataCodecError};
use crate::proof::{verify_proof, ProofError, ProofPool, RuleBook};
use crate::term::{TermNode, TermPool};

#[derive(Debug)]
pub enum LatticeStoreError {
    Slate(SlateError),
    Codec(StrataCodecError),
    Proof(ProofError),
    NotFound,
    CorruptEntry,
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
        Ok(Self { db })
    }

    pub fn put_term(&mut self, pool: &TermPool, id: u32) -> Result<[u8; 32], LatticeStoreError> {
        let (digest, wire) = export_term_wire(pool, id)?;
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
        self.db.transact(tx)?;
        Ok(digest)
    }

    pub fn find_term_eid(&self, hash: &[u8; 32]) -> Result<Option<u64>, LatticeStoreError> {
        let a_hash = self.db.attr_id(":term/hash").ok_or(LatticeStoreError::NotFound)?;
        let entries = self.db.scan_ave_attr(a_hash)?;
        for ent in entries {
            if let Some(bytes) = self.read_bin_val(ent.v) {
                if bytes.as_slice() == hash {
                    return Ok(Some(ent.e));
                }
            }
        }
        Ok(None)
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
        let mut out = Vec::new();
        for ent in self.db.scan_ave_attr(a_lhs)? {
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
        let a_sym = self.db.attr_id(":name/sym").ok_or(LatticeStoreError::NotFound)?;
        let a_hash = self.db.attr_id(":name/hash").ok_or(LatticeStoreError::NotFound)?;
        for ent in self.db.scan_ave_attr(a_sym)? {
            if self.read_str_val(ent.v).as_deref() == Some(name) {
                for he in self.db.scan_eav(ent.e, Some(a_hash))? {
                    if let Some(hb) = self.read_bin_val(he.v) {
                        if hb.len() == 32 {
                            let mut digest = [0u8; 32];
                            digest.copy_from_slice(&hb);
                            let tid = self.get_term(&digest, out_pool)?;
                            return Ok(Some((digest, tid)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Resolves a hex hash prefix (like Unison `#abcd...`) against stored `:term/hash` entries.
    pub fn resolve_hash_prefix(
        &self,
        hex_prefix: &str,
        out_pool: &mut TermPool,
    ) -> Result<Option<([u8; 32], u32)>, LatticeStoreError> {
        let a_hash = self.db.attr_id(":term/hash").ok_or(LatticeStoreError::NotFound)?;
        let prefix_lower = hex_prefix.to_ascii_lowercase();
        let mut found: Option<[u8; 32]> = None;
        for ent in self.db.scan_ave_attr(a_hash)? {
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
}
