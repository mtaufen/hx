use std::collections::BTreeMap;
use strata::strata::{StrataRef, StrataStore};
use strata::val64::Val64;
use crate::db::{SlateDb, SlateError, SlateSnapshot};
use crate::lsm::BlockCache;
use crate::query::DbView;
use crate::query_ast::QueryVal;
use crate::schema::Cardinality;
use crate::storage::Storage;

#[derive(Clone, Debug)]
pub enum PullAttr {
    DbId,
    Wildcard,
    Field {
        attr: String,
        alias: Option<String>,
        default: Option<QueryVal>,
    },
    Nested {
        attr: String,
        alias: Option<String>,
        spec: PullSpec,
        limit: Option<usize>,
    },
    ReverseRef {
        attr: String,
        alias: Option<String>,
        spec: PullSpec,
        limit: Option<usize>,
    },
}

#[derive(Clone, Default, Debug)]
pub struct PullSpec {
    pub attrs: Vec<PullAttr>,
}

impl PullSpec {
    pub fn new() -> Self {
        Self { attrs: Vec::new() }
    }

    pub fn with_id(mut self) -> Self {
        self.attrs.push(PullAttr::DbId);
        self
    }

    pub fn wildcard(mut self) -> Self {
        self.attrs.push(PullAttr::Wildcard);
        self
    }

    pub fn field(mut self, attr: impl Into<String>) -> Self {
        self.attrs.push(PullAttr::Field {
            attr: attr.into(),
            alias: None,
            default: None,
        });
        self
    }

    pub fn field_default(mut self, attr: impl Into<String>, default: impl Into<QueryVal>) -> Self {
        self.attrs.push(PullAttr::Field {
            attr: attr.into(),
            alias: None,
            default: Some(default.into()),
        });
        self
    }

    pub fn nested(mut self, attr: impl Into<String>, spec: PullSpec) -> Self {
        self.attrs.push(PullAttr::Nested {
            attr: attr.into(),
            alias: None,
            spec,
            limit: None,
        });
        self
    }

    pub fn reverse_ref(
        mut self,
        attr: impl Into<String>,
        alias: impl Into<String>,
        spec: PullSpec,
    ) -> Self {
        self.attrs.push(PullAttr::ReverseRef {
            attr: attr.into(),
            alias: Some(alias.into()),
            spec,
            limit: None,
        });
        self
    }
}

fn encode_default_qv(out_store: &mut StrataStore, qv: &QueryVal) -> Result<StrataRef, SlateError> {
    match qv {
        QueryVal::Nil => Ok(StrataStore::nil()),
        QueryVal::Bool(b) => Ok(StrataStore::bool(*b)),
        QueryVal::Int(i) => out_store.int(*i).ok_or(SlateError::ArenaFull),
        QueryVal::UInt(u) => out_store.uint(*u).ok_or(SlateError::ArenaFull),
        QueryVal::Float(f) => Ok(StrataStore::f64(*f)),
        QueryVal::Str(s) => out_store.str_bytes(s.as_bytes()).ok_or(SlateError::ArenaFull),
        QueryVal::Bin(b) => out_store.bin(b).ok_or(SlateError::ArenaFull),
        QueryVal::Raw(_) => Ok(StrataStore::nil()),
    }
}

pub fn pull_entity_with_view<S: Storage>(
    view: &DbView<'_, S>,
    eid: u64,
    spec: &PullSpec,
    out_store: &mut StrataStore,
    depth: usize,
) -> Result<StrataRef, SlateError> {
    const MAX_PULL_DEPTH: usize = 64;
    if depth >= MAX_PULL_DEPTH {
        return out_store.uint(eid).ok_or(SlateError::ArenaFull);
    }

    let all_eav = view.scan_eav(eid, None)?;
    let mut by_attr: BTreeMap<u32, Vec<u64>> = BTreeMap::new();
    for ent in &all_eav {
        by_attr.entry(ent.a).or_default().push(ent.v);
    }

    let mut pairs: Vec<(String, StrataRef)> = Vec::new();
    let mut include_id = false;

    for pa in &spec.attrs {
        match pa {
            PullAttr::DbId => {
                include_id = true;
            }
            PullAttr::Wildcard => {
                include_id = true;
                for (&aid, vals) in &by_attr {
                    let name = view
                        .store
                        .syms
                        .get_name(aid)
                        .and_then(|b| std::str::from_utf8(b).ok())
                        .unwrap_or("?")
                        .to_string();
                    let sc = view.schema.get(aid);
                    if sc.cardinality == Cardinality::Many {
                        let mut elems = Vec::with_capacity(vals.len());
                        for &raw in vals {
                            elems.push(
                                view.export_val_full(Val64 { raw }, out_store)
                                    .ok_or(SlateError::ArenaFull)?,
                            );
                        }
                        let vref = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
                        pairs.push((name, vref));
                    } else if let Some(&raw) = vals.first() {
                        let vref = view
                            .export_val_full(Val64 { raw }, out_store)
                            .ok_or(SlateError::ArenaFull)?;
                        pairs.push((name, vref));
                    }
                }
            }
            PullAttr::Field { attr, alias, default } => {
                let key = alias.clone().unwrap_or_else(|| attr.clone());
                let aid_opt = view.store.syms.lookup(attr.as_bytes());
                if let Some(aid) = aid_opt {
                    if let Some(vals) = by_attr.get(&aid) {
                        let sc = view.schema.get(aid);
                        if sc.cardinality == Cardinality::Many {
                            let mut elems = Vec::with_capacity(vals.len());
                            for &raw in vals {
                                elems.push(
                                    view.export_val_full(Val64 { raw }, out_store)
                                        .ok_or(SlateError::ArenaFull)?,
                                );
                            }
                            let vref = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
                            pairs.push((key, vref));
                        } else if let Some(&raw) = vals.first() {
                            let vref = view
                                .export_val_full(Val64 { raw }, out_store)
                                .ok_or(SlateError::ArenaFull)?;
                            pairs.push((key, vref));
                        }
                        continue;
                    }
                }
                if let Some(def) = default {
                    pairs.push((key, encode_default_qv(out_store, def)?));
                }
            }
            PullAttr::Nested { attr, alias, spec: sub_spec, limit } => {
                let key = alias.clone().unwrap_or_else(|| attr.clone());
                if let Some(aid) = view.store.syms.lookup(attr.as_bytes()) {
                    if let Some(vals) = by_attr.get(&aid) {
                        let sc = view.schema.get(aid);
                        if sc.cardinality == Cardinality::Many {
                            let cap = limit.unwrap_or(vals.len()).min(vals.len());
                            let mut elems = Vec::with_capacity(cap);
                            for &raw in vals.iter().take(cap) {
                                if let Some(child_eid) = view.decode_eid_raw(raw) {
                                    elems.push(pull_entity_with_view(
                                        view,
                                        child_eid,
                                        sub_spec,
                                        out_store,
                                        depth + 1,
                                    )?);
                                }
                            }
                            let vref = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
                            pairs.push((key, vref));
                        } else if let Some(&raw) = vals.first() {
                            if let Some(child_eid) = view.decode_eid_raw(raw) {
                                let child = pull_entity_with_view(
                                    view,
                                    child_eid,
                                    sub_spec,
                                    out_store,
                                    depth + 1,
                                )?;
                                pairs.push((key, child));
                            }
                        }
                    }
                }
            }
            PullAttr::ReverseRef { attr, alias, spec: sub_spec, limit } => {
                let key = alias.clone().unwrap_or_else(|| format!("_{}", attr));
                if let Some(aid) = view.store.syms.lookup(attr.as_bytes()) {
                    let refs = view.scan_vae(eid, Some(aid))?;
                    let cap = limit.unwrap_or(refs.len()).min(refs.len());
                    let mut elems = Vec::with_capacity(cap);
                    for vent in refs.into_iter().take(cap) {
                        elems.push(pull_entity_with_view(
                            view,
                            vent.e,
                            sub_spec,
                            out_store,
                            depth + 1,
                        )?);
                    }
                    let vref = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
                    pairs.push((key, vref));
                }
            }
        }
    }

    if include_id && !pairs.iter().any(|(k, _)| k == ":db/id") {
        let id_ref = out_store.uint(eid).ok_or(SlateError::ArenaFull)?;
        pairs.insert(0, (":db/id".to_string(), id_ref));
    }

    // Deduplicate keys preserving last definition
    let mut final_pairs: Vec<(String, StrataRef)> = Vec::with_capacity(pairs.len());
    for (k, v) in pairs {
        if let Some(pos) = final_pairs.iter().position(|(ek, _)| *ek == k) {
            final_pairs[pos].1 = v;
        } else {
            final_pairs.push((k, v));
        }
    }
    let refs: Vec<(&[u8], StrataRef)> = final_pairs.iter().map(|(k, v)| (k.as_bytes(), *v)).collect();
    out_store.record_new(&refs).ok_or(SlateError::ArenaFull)
}

impl<S: Storage> SlateDb<S> {
    pub fn pull(&self, eid: u64, spec: &PullSpec) -> Result<(StrataStore, StrataRef), SlateError> {
        let view = DbView::from_db(self);
        let mut out_store = StrataStore::new();
        let root = pull_entity_with_view(&view, eid, spec, &mut out_store, 0)?;
        out_store.freeze();
        Ok((out_store, root))
    }

    pub fn pull_many(
        &self,
        eids: &[u64],
        spec: &PullSpec,
    ) -> Result<(StrataStore, StrataRef), SlateError> {
        let view = DbView::from_db(self);
        let mut out_store = StrataStore::new();
        let mut elems = Vec::with_capacity(eids.len());
        for &eid in eids {
            elems.push(pull_entity_with_view(&view, eid, spec, &mut out_store, 0)?);
        }
        let root = out_store.vec_from_slice(&elems).ok_or(SlateError::ArenaFull)?;
        out_store.freeze();
        Ok((out_store, root))
    }
}

impl SlateSnapshot {
    pub fn pull<S: Storage>(
        &self,
        storage: &S,
        eid: u64,
        spec: &PullSpec,
    ) -> Result<(StrataStore, StrataRef), SlateError> {
        let cache = BlockCache::new();
        let view = DbView {
            manifest: &self.manifest,
            store: &self.store,
            schema: &self.schema,
            storage,
            cache: &cache,
            telemetry: None,
            roaring: Some(&self.roaring),
            columnar_fresh: false,
        };
        let mut out_store = StrataStore::new();
        let root = pull_entity_with_view(&view, eid, spec, &mut out_store, 0)?;
        out_store.freeze();
        Ok((out_store, root))
    }
}
