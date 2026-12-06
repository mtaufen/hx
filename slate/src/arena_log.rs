use strata::arena::Arena;
use strata::hash::blake3_hash;
use strata::node::rebase_val64;
use strata::shape::{ShapeCache, SymbolTable};
use strata::strata::{StrataRef, StrataStore};
use strata::val64::{KIND_EXT, Val64, ValTag, decode_ref44, val_tag};
use strata::wire::canonical_clone_val;
use crate::blob::{alloc_blob_ref_in_store, read_blob_ref_from_arena};
use crate::schema::SchemaRegistry;
use crate::storage::{Storage, StorageError};

/// Normalize any `StrataRef` from an external `StrataStore` into `dst` so the
/// returned `Val64` uses `slot_base == 0` (self-contained 8-byte handle).
pub fn import_val_to_db(
    src_store: &StrataStore,
    src_ref: StrataRef,
    dst_store: &mut StrataStore,
) -> Option<Val64> {
    match val_tag(src_ref.val) {
        ValTag::Nil
        | ValTag::Bool
        | ValTag::I48
        | ValTag::F64
        | ValTag::InlineStr
        | ValTag::InlineBin
        | ValTag::EmptyVec
        | ValTag::EmptyMap => {
            // Fast path: 8-byte immediate requires zero arena copying!
            Some(src_ref.val)
        }
        ValTag::Tombstone | ValTag::Invalid => None,
        ValTag::Ref44 => {
            if decode_ref44(src_ref.val).0 == KIND_EXT {
                if let Some(bref) = read_blob_ref_from_arena(&src_store.arena, src_ref.slot_base, src_ref.val) {
                    return alloc_blob_ref_in_store(dst_store, &bref);
                }
            }
            let (base, cloned) = canonical_clone_val(
                &src_store.arena,
                &src_store.syms,
                &mut dst_store.arena,
                &mut dst_store.syms,
                &mut dst_store.shapes,
                src_ref.slot_base,
                src_ref.val,
                0,
            )?;
            if val_tag(cloned) != ValTag::Ref44 {
                return Some(cloned);
            }
            rebase_val64(cloned, base, 0, dst_store.arena.len(), false)
        }
    }
}

/// Export a DB-internal `Val64` (`slot_base == 0`) into an output `StrataStore`.
pub fn export_val_from_db(
    db_store: &StrataStore,
    db_val: Val64,
    out_store: &mut StrataStore,
) -> Option<StrataRef> {
    match val_tag(db_val) {
        ValTag::Nil
        | ValTag::Bool
        | ValTag::I48
        | ValTag::F64
        | ValTag::InlineStr
        | ValTag::InlineBin
        | ValTag::EmptyVec
        | ValTag::EmptyMap => Some(StrataRef {
            slot_base: 0,
            val: db_val,
        }),
        ValTag::Tombstone | ValTag::Invalid => None,
        ValTag::Ref44 => {
            if decode_ref44(db_val).0 == KIND_EXT {
                if let Some(bref) = read_blob_ref_from_arena(&db_store.arena, 0, db_val) {
                    if let Some(v) = alloc_blob_ref_in_store(out_store, &bref) {
                        return Some(StrataRef { slot_base: 0, val: v });
                    }
                }
            }
            let (base, cloned) = canonical_clone_val(
                &db_store.arena,
                &db_store.syms,
                &mut out_store.arena,
                &mut out_store.syms,
                &mut out_store.shapes,
                0,
                db_val,
                0,
            )?;
            Some(StrataRef {
                slot_base: base,
                val: cloned,
            })
        }
    }
}

/// Encode `Arena` + `SymbolTable` + `SchemaRegistry` into a BLAKE3-protected byte payload.
pub fn encode_arena_checkpoint(store: &StrataStore, schema: &SchemaRegistry) -> Vec<u8> {
    let schema_bytes = schema.encode_bytes(&store.syms);
    let words = &store.arena.words;
    let total_cap = 16 + schema_bytes.len() + words.len() * 8 + 32;
    let mut out = Vec::with_capacity(total_cap);
    out.extend_from_slice(&(schema_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&(words.len() as u64).to_le_bytes());
    out.extend_from_slice(&(store.arena.freeze_watermark as u64).to_le_bytes());
    out.extend_from_slice(&schema_bytes);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    let digest = blake3_hash(&out);
    out.extend_from_slice(&digest);
    out
}

pub fn decode_arena_checkpoint(data: &[u8]) -> Option<(StrataStore, SchemaRegistry)> {
    if data.len() < 20 + 32 {
        return None;
    }
    let payload = &data[..data.len() - 32];
    let digest = blake3_hash(payload);
    if digest != data[data.len() - 32..] {
        return None;
    }
    let schema_len = u32::from_le_bytes(payload[0..4].try_into().ok()?) as usize;
    let word_count = u64::from_le_bytes(payload[4..12].try_into().ok()?) as usize;
    let watermark = u64::from_le_bytes(payload[12..20].try_into().ok()?) as usize;
    let off = 20usize;
    if off + schema_len + word_count * 8 != payload.len() {
        return None;
    }
    let (syms, schema) = SchemaRegistry::decode_bytes(&payload[off..off + schema_len])?;
    let woff = off + schema_len;
    let mut words = Vec::with_capacity(word_count);
    for i in 0..word_count {
        let p = woff + i * 8;
        words.push(u64::from_le_bytes(payload[p..p + 8].try_into().ok()?));
    }
    let mut arena = Arena::from_frozen_words(words);
    if watermark <= arena.words.len() {
        arena.freeze_watermark = watermark;
    }
    let mut store = StrataStore::new();
    store.arena = arena;
    store.syms = syms;
    store.shapes = ShapeCache::new();
    Some((store, schema))
}

pub fn write_arena_checkpoint(
    store: &StrataStore,
    schema: &SchemaRegistry,
    next_page: &mut u64,
    storage: &mut dyn Storage,
) -> Result<(u64, u32), StorageError> {
    let bytes = encode_arena_checkpoint(store, schema);
    let start_page = *next_page;
    let pages = ((bytes.len() + crate::block::PAGE_SIZE - 1) / crate::block::PAGE_SIZE).max(1) as u64;
    storage.write_pages_contiguous(start_page, &bytes)?;
    *next_page += pages;
    Ok((start_page, bytes.len() as u32))
}

pub fn read_arena_checkpoint(
    storage: &dyn Storage,
    start_page: u64,
    byte_len: u32,
) -> Result<(StrataStore, SchemaRegistry), StorageError> {
    if byte_len == 0 {
        return Ok((StrataStore::new(), SchemaRegistry::new()));
    }
    let bytes = storage.read_pages_contiguous(start_page, byte_len as usize)?;
    decode_arena_checkpoint(&bytes).ok_or(StorageError::ChecksumMismatch)
}

/// Encode just `SymbolTable` + `SchemaRegistry` (~hundreds of bytes) with BLAKE3 integrity.
pub fn encode_sym_schema(store: &StrataStore, schema: &SchemaRegistry) -> Vec<u8> {
    let sc_bytes = schema.encode_bytes(&store.syms);
    let mut out = Vec::with_capacity(4 + sc_bytes.len() + 32);
    out.extend_from_slice(&(sc_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&sc_bytes);
    let digest = blake3_hash(&out);
    out.extend_from_slice(&digest);
    out
}

pub fn decode_sym_schema(data: &[u8]) -> Option<(SymbolTable, SchemaRegistry)> {
    if data.len() < 4 + 32 {
        return None;
    }
    let payload = &data[..data.len() - 32];
    if blake3_hash(payload) != data[data.len() - 32..] {
        return None;
    }
    let sc_len = u32::from_le_bytes(payload[0..4].try_into().ok()?) as usize;
    if 4 + sc_len != payload.len() {
        return None;
    }
    SchemaRegistry::decode_bytes(&payload[4..])
}

/// Encode an incremental slice of arena words `[word_start .. word_start + words.len()]`
/// with BLAKE3 integrity.
pub fn encode_arena_chunk(word_start: u64, words: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + words.len() * 8 + 32);
    out.extend_from_slice(&word_start.to_le_bytes());
    out.extend_from_slice(&(words.len() as u64).to_le_bytes());
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    let digest = blake3_hash(&out);
    out.extend_from_slice(&digest);
    out
}

pub fn decode_arena_chunk(data: &[u8], expected_start: u64) -> Option<Vec<u64>> {
    if data.len() < 16 + 32 {
        return None;
    }
    let payload = &data[..data.len() - 32];
    if blake3_hash(payload) != data[data.len() - 32..] {
        return None;
    }
    let word_start = u64::from_le_bytes(payload[0..8].try_into().ok()?);
    let word_count = u64::from_le_bytes(payload[8..16].try_into().ok()?) as usize;
    if word_start != expected_start || 16 + word_count * 8 != payload.len() {
        return None;
    }
    let mut words = Vec::with_capacity(word_count);
    for i in 0..word_count {
        let p = 16 + i * 8;
        words.push(u64::from_le_bytes(payload[p..p + 8].try_into().ok()?));
    }
    Some(words)
}

/// Vacuum & cryptographically scrub unreachable arena words and obsolete arena pages.
/// Rewrites live `Ref44` values from `live_vals` into a fresh frozen `StrataStore`
/// and returns a remapping `old_val_raw -> new_val_raw`.
pub fn vacuum_store_and_scrub(
    old_store: &mut StrataStore,
    schema: &SchemaRegistry,
    live_vals: &[u64],
) -> Option<(StrataStore, Vec<(u64, u64)>)> {
    let mut new_store = StrataStore::new();
    // Preserve all interned schema symbols in exact ID order so attr_ids stay valid!
    for sym in &old_store.syms.symbols {
        new_store.syms.intern(sym)?;
    }
    let _ = schema;
    let mut remap = Vec::new();
    let mut seen = std::collections::HashMap::<u64, u64>::new();
    for &raw in live_vals {
        let v = Val64 { raw };
        if val_tag(v) != ValTag::Ref44 {
            continue;
        }
        if let Some(&new_raw) = seen.get(&raw) {
            remap.push((raw, new_raw));
            continue;
        }
        let new_val = if decode_ref44(v).0 == KIND_EXT {
            if let Some(bref) = read_blob_ref_from_arena(&old_store.arena, 0, v) {
                alloc_blob_ref_in_store(&mut new_store, &bref)?
            } else {
                continue;
            }
        } else {
            let (base, cloned) = canonical_clone_val(
                &old_store.arena,
                &old_store.syms,
                &mut new_store.arena,
                &mut new_store.syms,
                &mut new_store.shapes,
                0,
                v,
                0,
            )?;
            if val_tag(cloned) == ValTag::Ref44 {
                rebase_val64(cloned, base, 0, new_store.arena.len(), false)?
            } else {
                cloned
            }
        };
        seen.insert(raw, new_val.raw);
        remap.push((raw, new_val.raw));
    }
    new_store.freeze();
    // Cryptographically scrub old arena words in RAM
    old_store.arena.secure_scrub_all();
    Some((new_store, remap))
}
