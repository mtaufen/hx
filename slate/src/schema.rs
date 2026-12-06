use std::collections::HashMap;
use std::sync::RwLock;
use std::sync::atomic::{AtomicU64, Ordering};
use strata::shape::SymbolTable;

pub const INLINE_TELEMETRY_ATTRS: usize = 256;

#[derive(Default)]
pub struct AttrCounters {
    pub ave_reads: AtomicU64,
    pub ave_writes: AtomicU64,
    pub eav_reads: AtomicU64,
    pub ave_point_reads: AtomicU64,
}

pub struct AttrTelemetryTable {
    pub inline: Box<[AttrCounters; INLINE_TELEMETRY_ATTRS]>,
    pub extra: RwLock<Vec<AttrCounters>>,
}

impl Default for AttrTelemetryTable {
    fn default() -> Self {
        Self::new()
    }
}

impl AttrTelemetryTable {
    pub fn new() -> Self {
        let mut v = Vec::with_capacity(INLINE_TELEMETRY_ATTRS);
        for _ in 0..INLINE_TELEMETRY_ATTRS {
            v.push(AttrCounters::default());
        }
        let boxed: Box<[AttrCounters; INLINE_TELEMETRY_ATTRS]> = v
            .into_boxed_slice()
            .try_into()
            .unwrap_or_else(|_| unreachable!());
        Self {
            inline: boxed,
            extra: RwLock::new(Vec::new()),
        }
    }

    #[inline]
    pub fn record_ave_write(&self, aid: u32) {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            self.inline[idx].ave_writes.fetch_add(1, Ordering::Relaxed);
            return;
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        {
            let rd = self.extra.read().unwrap();
            if ex_idx < rd.len() {
                rd[ex_idx].ave_writes.fetch_add(1, Ordering::Relaxed);
                return;
            }
        }
        let mut wr = self.extra.write().unwrap();
        while wr.len() <= ex_idx {
            wr.push(AttrCounters::default());
        }
        wr[ex_idx].ave_writes.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub fn record_ave_read(&self, aid: u32) {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            self.inline[idx].ave_reads.fetch_add(1, Ordering::Relaxed);
            return;
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        {
            let rd = self.extra.read().unwrap();
            if ex_idx < rd.len() {
                rd[ex_idx].ave_reads.fetch_add(1, Ordering::Relaxed);
                return;
            }
        }
        let mut wr = self.extra.write().unwrap();
        while wr.len() <= ex_idx {
            wr.push(AttrCounters::default());
        }
        wr[ex_idx].ave_reads.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub fn record_eav_read(&self, aid: u32) {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            self.inline[idx].eav_reads.fetch_add(1, Ordering::Relaxed);
            return;
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        {
            let rd = self.extra.read().unwrap();
            if ex_idx < rd.len() {
                rd[ex_idx].eav_reads.fetch_add(1, Ordering::Relaxed);
                return;
            }
        }
        let mut wr = self.extra.write().unwrap();
        while wr.len() <= ex_idx {
            wr.push(AttrCounters::default());
        }
        wr[ex_idx].eav_reads.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub fn record_ave_point_read(&self, aid: u32) {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            self.inline[idx].ave_point_reads.fetch_add(1, Ordering::Relaxed);
            return;
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        {
            let rd = self.extra.read().unwrap();
            if ex_idx < rd.len() {
                rd[ex_idx].ave_point_reads.fetch_add(1, Ordering::Relaxed);
                return;
            }
        }
        let mut wr = self.extra.write().unwrap();
        while wr.len() <= ex_idx {
            wr.push(AttrCounters::default());
        }
        wr[ex_idx].ave_point_reads.fetch_add(1, Ordering::Relaxed);
    }

    pub fn ave_point_reads(&self, aid: u32) -> u64 {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            return self.inline[idx].ave_point_reads.load(Ordering::Relaxed);
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        let rd = self.extra.read().unwrap();
        if ex_idx < rd.len() {
            return rd[ex_idx].ave_point_reads.load(Ordering::Relaxed);
        }
        0
    }

    pub fn snapshot(&self, aid: u32) -> (u64, u64, u64) {
        let idx = aid as usize;
        if idx < INLINE_TELEMETRY_ATTRS {
            let c = &self.inline[idx];
            return (
                c.ave_reads.load(Ordering::Relaxed),
                c.ave_writes.load(Ordering::Relaxed),
                c.eav_reads.load(Ordering::Relaxed),
            );
        }
        let ex_idx = idx - INLINE_TELEMETRY_ATTRS;
        let rd = self.extra.read().unwrap();
        if ex_idx < rd.len() {
            let c = &rd[ex_idx];
            return (
                c.ave_reads.load(Ordering::Relaxed),
                c.ave_writes.load(Ordering::Relaxed),
                c.eav_reads.load(Ordering::Relaxed),
            );
        }
        (0, 0, 0)
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum ValueType {
    Any,
    Nil,
    Bool,
    Int,
    Float,
    Number,
    Str,
    Bin,
    Ref,
    Vec,
    Map,
    Set,
    Record,
    Variant,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Cardinality {
    One,
    Many,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum UniqueMode {
    None,
    Identity,
    Value,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct AttrSchema {
    pub value_type: ValueType,
    pub cardinality: Cardinality,
    pub unique: UniqueMode,
    pub noindex: bool,
    pub is_ref: bool,
}

impl Default for AttrSchema {
    fn default() -> Self {
        Self {
            value_type: ValueType::Any,
            cardinality: Cardinality::One,
            unique: UniqueMode::None,
            noindex: false,
            is_ref: false,
        }
    }
}

impl AttrSchema {
    pub fn new(value_type: ValueType) -> Self {
        Self {
            value_type,
            cardinality: Cardinality::One,
            unique: UniqueMode::None,
            noindex: false,
            is_ref: value_type == ValueType::Ref,
        }
    }

    pub fn unique(mut self, unique: UniqueMode) -> Self {
        self.unique = unique;
        self
    }

    pub fn cardinality(mut self, cardinality: Cardinality) -> Self {
        self.cardinality = cardinality;
        self
    }

    pub fn ref_one() -> Self {
        Self {
            value_type: ValueType::Ref,
            cardinality: Cardinality::One,
            unique: UniqueMode::None,
            noindex: false,
            is_ref: true,
        }
    }

    pub fn ref_many() -> Self {
        Self {
            value_type: ValueType::Ref,
            cardinality: Cardinality::Many,
            unique: UniqueMode::None,
            noindex: false,
            is_ref: true,
        }
    }

    pub fn unique_identity(value_type: ValueType) -> Self {
        Self {
            value_type,
            cardinality: Cardinality::One,
            unique: UniqueMode::Identity,
            noindex: false,
            is_ref: value_type == ValueType::Ref,
        }
    }

    pub fn unique_value(value_type: ValueType) -> Self {
        Self {
            value_type,
            cardinality: Cardinality::One,
            unique: UniqueMode::Value,
            noindex: false,
            is_ref: value_type == ValueType::Ref,
        }
    }

    pub fn many(value_type: ValueType) -> Self {
        Self {
            value_type,
            cardinality: Cardinality::Many,
            unique: UniqueMode::None,
            noindex: false,
            is_ref: value_type == ValueType::Ref,
        }
    }

    pub fn noindex(value_type: ValueType) -> Self {
        Self {
            value_type,
            cardinality: Cardinality::One,
            unique: UniqueMode::None,
            noindex: true,
            is_ref: false,
        }
    }
}

#[derive(Clone)]
pub struct SchemaRegistry {
    pub schemas: HashMap<u32, AttrSchema>,
}

impl Default for SchemaRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl SchemaRegistry {
    pub fn new() -> Self {
        Self { schemas: HashMap::new() }
    }

    pub fn define(&mut self, syms: &mut SymbolTable, attr: &str, schema: AttrSchema) -> Option<u32> {
        let sid = syms.intern(attr.as_bytes())?;
        self.schemas.insert(sid, schema);
        Some(sid)
    }

    pub fn get(&self, attr_id: u32) -> AttrSchema {
        self.schemas.get(&attr_id).copied().unwrap_or_default()
    }

    pub fn resolve_id(&self, syms: &SymbolTable, attr: &str) -> Option<u32> {
        syms.lookup(attr.as_bytes())
    }

    pub fn encode_bytes(&self, syms: &SymbolTable) -> Vec<u8> {
        let mut out = Vec::new();
        let sym_count = syms.symbols.len() as u32;
        out.extend_from_slice(&sym_count.to_le_bytes());
        for s in &syms.symbols {
            let len = s.len() as u32;
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(s);
        }
        let mut pairs: Vec<(u32, AttrSchema)> = self.schemas.iter().map(|(&k, &v)| (k, v)).collect();
        pairs.sort_by_key(|(k, _)| *k);
        out.extend_from_slice(&(pairs.len() as u32).to_le_bytes());
        for (aid, sc) in pairs {
            out.extend_from_slice(&aid.to_le_bytes());
            out.push(sc.value_type as u8);
            out.push(sc.cardinality as u8);
            out.push(sc.unique as u8);
            out.push(if sc.noindex { 1 } else { 0 } | if sc.is_ref { 2 } else { 0 });
        }
        out
    }

    pub fn decode_bytes(data: &[u8]) -> Option<(SymbolTable, Self)> {
        if data.len() < 4 {
            return None;
        }
        let mut off = 0usize;
        let sym_count = u32::from_le_bytes(data[off..off + 4].try_into().ok()?) as usize;
        off += 4;
        let mut syms = SymbolTable::new();
        for _ in 0..sym_count {
            if off + 4 > data.len() {
                return None;
            }
            let slen = u32::from_le_bytes(data[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            if off + slen > data.len() {
                return None;
            }
            syms.intern(&data[off..off + slen])?;
            off += slen;
        }
        if off + 4 > data.len() {
            return None;
        }
        let sc_count = u32::from_le_bytes(data[off..off + 4].try_into().ok()?) as usize;
        off += 4;
        let mut reg = Self::new();
        for _ in 0..sc_count {
            if off + 8 > data.len() {
                return None;
            }
            let aid = u32::from_le_bytes(data[off..off + 4].try_into().ok()?);
            let vt = match data[off + 4] {
                0 => ValueType::Any,
                1 => ValueType::Nil,
                2 => ValueType::Bool,
                3 => ValueType::Int,
                4 => ValueType::Float,
                5 => ValueType::Number,
                6 => ValueType::Str,
                7 => ValueType::Bin,
                8 => ValueType::Ref,
                9 => ValueType::Vec,
                10 => ValueType::Map,
                11 => ValueType::Set,
                12 => ValueType::Record,
                13 => ValueType::Variant,
                _ => return None,
            };
            let card = match data[off + 5] {
                0 => Cardinality::One,
                1 => Cardinality::Many,
                _ => return None,
            };
            let uniq = match data[off + 6] {
                0 => UniqueMode::None,
                1 => UniqueMode::Identity,
                2 => UniqueMode::Value,
                _ => return None,
            };
            let flags = data[off + 7];
            reg.schemas.insert(
                aid,
                AttrSchema {
                    value_type: vt,
                    cardinality: card,
                    unique: uniq,
                    noindex: (flags & 1) != 0,
                    is_ref: (flags & 2) != 0,
                },
            );
            off += 8;
        }
        Some((syms, reg))
    }
}
