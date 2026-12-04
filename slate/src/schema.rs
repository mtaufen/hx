use std::collections::HashMap;
use strata::shape::SymbolTable;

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
