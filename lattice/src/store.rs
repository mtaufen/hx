use slate::{
    AttrSchema, Cardinality, EntityArg, MemStorage, SlateDb, SlateError, TxBuilder, TxVal,
    UniqueMode, ValueType,
};
use strata::strata::StrataRef;
use strata::val64::Val64;

use crate::dialect::{
    export_term_wire, hash_term_blake3, import_term_wire, import_term_wire_bounded,
    StrataCodecError,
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
                    }
                }
                put_u32(&mut out, c.pool.args.len() as u32);
                for &a in &c.pool.args {
                    put_u32(&mut out, a);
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
