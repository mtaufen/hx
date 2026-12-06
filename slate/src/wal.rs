use strata::hash::blake3_hash;
use strata::strata::StrataStore;
use strata::val64::{KIND_EXT, Val64, ValTag, decode_ref44, val_tag};
use crate::blob::{BlobChunkMeta, BlobManifestEntry, read_blob_ref_from_arena};
use crate::block::{AveEntry, EavEntry, OP_ASSERT, OP_RETRACT, PAGE_SIZE, VaeEntry};
use crate::collation::{RANK_BIN, RANK_STR, val64_to_key16};
use crate::lsm::Manifest;
use crate::schema::{AttrSchema, Cardinality, SchemaRegistry, UniqueMode, ValueType};
use crate::storage::{
    Storage, StorageError, WAL_HEADER_SIZE, WalHeader, parse_wal_header_fields,
    write_wal_header_fields,
};

pub struct WalDeltaRef<'a> {
    pub new_syms: &'a [Vec<u8>],
    pub new_schemas: &'a [(u32, AttrSchema)],
    pub word_start: u64,
    pub new_words: &'a [u64],
    pub eav_entries: &'a [EavEntry],
    pub new_blobs: &'a [BlobManifestEntry],
}

fn decode_value_type(b: u8) -> Option<ValueType> {
    match b {
        0 => Some(ValueType::Any),
        1 => Some(ValueType::Nil),
        2 => Some(ValueType::Bool),
        3 => Some(ValueType::Int),
        4 => Some(ValueType::Float),
        5 => Some(ValueType::Number),
        6 => Some(ValueType::Str),
        7 => Some(ValueType::Bin),
        8 => Some(ValueType::Ref),
        9 => Some(ValueType::Vec),
        10 => Some(ValueType::Map),
        11 => Some(ValueType::Set),
        12 => Some(ValueType::Record),
        13 => Some(ValueType::Variant),
        _ => None,
    }
}

pub fn encode_wal_payload_into(delta: &WalDeltaRef<'_>, out: &mut Vec<u8>) {
    out.extend_from_slice(&(delta.new_syms.len() as u32).to_le_bytes());
    for s in delta.new_syms {
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
        out.extend_from_slice(s);
    }
    out.extend_from_slice(&(delta.new_schemas.len() as u32).to_le_bytes());
    for &(aid, sc) in delta.new_schemas {
        out.extend_from_slice(&aid.to_le_bytes());
        out.push(sc.value_type as u8);
        out.push(sc.cardinality as u8);
        out.push(sc.unique as u8);
        out.push(if sc.noindex { 1 } else { 0 } | if sc.is_ref { 2 } else { 0 });
    }
    out.extend_from_slice(&delta.word_start.to_le_bytes());
    out.extend_from_slice(&(delta.new_words.len() as u32).to_le_bytes());
    for &w in delta.new_words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(&(delta.eav_entries.len() as u32).to_le_bytes());
    for ent in delta.eav_entries {
        out.extend_from_slice(&ent.e.to_le_bytes());
        out.extend_from_slice(&ent.a.to_le_bytes());
        out.extend_from_slice(&ent.v.to_le_bytes());
        out.push(ent.op);
    }
    if !delta.new_blobs.is_empty() {
        out.extend_from_slice(b"SLWB1");
        out.extend_from_slice(&(delta.new_blobs.len() as u32).to_le_bytes());
        for b in delta.new_blobs {
            out.extend_from_slice(&b.root_hash);
            out.extend_from_slice(&b.total_len.to_le_bytes());
            out.push(if b.is_str { 1 } else { 0 });
            out.extend_from_slice(&b.refcount.to_le_bytes());
            out.extend_from_slice(&(b.chunks.len() as u32).to_le_bytes());
            for c in &b.chunks {
                out.extend_from_slice(&c.hash);
                out.extend_from_slice(&c.page_id.to_le_bytes());
                out.extend_from_slice(&c.raw_len.to_le_bytes());
                out.extend_from_slice(&c.stored_len.to_le_bytes());
                out.push(c.codec);
            }
        }
    }
}

pub fn encode_wal_payload(delta: &WalDeltaRef<'_>) -> Vec<u8> {
    let cap = 20
        + delta.new_syms.iter().map(|s| 4 + s.len()).sum::<usize>()
        + delta.new_schemas.len() * 8
        + delta.new_words.len() * 8
        + delta.eav_entries.len() * 21;
    let mut out = Vec::with_capacity(cap);
    encode_wal_payload_into(delta, &mut out);
    out
}

pub fn pages_needed_for_payload(payload_len: usize) -> u32 {
    let total = WAL_HEADER_SIZE + payload_len;
    ((total + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u32
}

/// Zero-allocation WAL frame writer using a caller-owned reusable `scratch` buffer.
/// Returns `Ok(Some((n_pages, frame_hash)))` on success, or `Ok(None)` if the
/// encoded frame exceeds `wal_rem_pages` (caller should checkpoint instead).
pub fn write_wal_delta_with_scratch(
    storage: &mut dyn Storage,
    scratch: &mut Vec<u8>,
    wal_start_page: u64,
    wal_cursor: u64,
    wal_rem_pages: u64,
    wal_epoch: u64,
    wal_seq: u64,
    prev_hash: [u8; 32],
    next_eid: u64,
    delta: &WalDeltaRef<'_>,
) -> Result<Option<(u32, [u8; 32])>, StorageError> {
    scratch.clear();
    scratch.resize(WAL_HEADER_SIZE, 0);
    encode_wal_payload_into(delta, scratch);
    let total_len = scratch.len();
    let payload_len = total_len - WAL_HEADER_SIZE;
    let n_pages = pages_needed_for_payload(payload_len);
    if (n_pages as u64) > wal_rem_pages {
        return Ok(None);
    }
    let padded_len = (n_pages as usize) * PAGE_SIZE;
    scratch.resize(padded_len, 0);
    let hdr = WalHeader {
        wal_epoch,
        wal_seq,
        n_pages,
        payload_len: payload_len as u32,
        prev_hash,
        next_eid,
    };
    write_wal_header_fields(&mut scratch[..PAGE_SIZE], &hdr);
    let frame_hash = blake3_hash(&scratch[..total_len]);
    scratch[32..64].copy_from_slice(&frame_hash);

    storage.write_pages_contiguous(wal_start_page + wal_cursor, scratch)?;
    storage.sync()?;
    Ok(Some((n_pages, frame_hash)))
}

pub fn write_wal_frame(
    storage: &mut dyn Storage,
    wal_start_page: u64,
    wal_cursor: u64,
    wal_epoch: u64,
    wal_seq: u64,
    prev_hash: [u8; 32],
    next_eid: u64,
    payload: &[u8],
) -> Result<(u32, [u8; 32]), StorageError> {
    let n_pages = pages_needed_for_payload(payload.len());
    let total_len = WAL_HEADER_SIZE + payload.len();
    let padded_len = (n_pages as usize) * PAGE_SIZE;
    let mut buf = vec![0u8; padded_len];
    let hdr = WalHeader {
        wal_epoch,
        wal_seq,
        n_pages,
        payload_len: payload.len() as u32,
        prev_hash,
        next_eid,
    };
    write_wal_header_fields(&mut buf[..PAGE_SIZE], &hdr);
    buf[WAL_HEADER_SIZE..total_len].copy_from_slice(payload);
    let frame_hash = blake3_hash(&buf[..total_len]);
    buf[32..64].copy_from_slice(&frame_hash);

    storage.write_pages_contiguous(wal_start_page + wal_cursor, &buf)?;
    storage.sync()?;
    Ok((n_pages, frame_hash))
}

fn apply_wal_payload(
    payload: &[u8],
    store: &mut StrataStore,
    schema: &mut SchemaRegistry,
    manifest: &mut Manifest,
    max_blob_end_page: &mut u64,
) -> Option<()> {
    let mut off = 0usize;
    let read_u32 = |off: &mut usize| -> Option<u32> {
        if *off + 4 > payload.len() { return None; }
        let v = u32::from_le_bytes(payload[*off..*off + 4].try_into().ok()?);
        *off += 4;
        Some(v)
    };
    let read_u64 = |off: &mut usize| -> Option<u64> {
        if *off + 8 > payload.len() { return None; }
        let v = u64::from_le_bytes(payload[*off..*off + 8].try_into().ok()?);
        *off += 8;
        Some(v)
    };

    let sym_cnt = read_u32(&mut off)? as usize;
    for _ in 0..sym_cnt {
        let slen = read_u32(&mut off)? as usize;
        if off + slen > payload.len() { return None; }
        store.syms.intern(&payload[off..off + slen])?;
        off += slen;
    }

    let sc_cnt = read_u32(&mut off)? as usize;
    for _ in 0..sc_cnt {
        if off + 8 > payload.len() { return None; }
        let aid = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?);
        let vt = decode_value_type(payload[off + 4])?;
        let card = match payload[off + 5] {
            0 => Cardinality::One,
            1 => Cardinality::Many,
            _ => return None,
        };
        let uniq = match payload[off + 6] {
            0 => UniqueMode::None,
            1 => UniqueMode::Identity,
            2 => UniqueMode::Value,
            _ => return None,
        };
        let flags = payload[off + 7];
        schema.schemas.insert(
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

    let word_start = read_u64(&mut off)? as usize;
    let word_cnt = read_u32(&mut off)? as usize;
    if word_start != store.arena.words.len() || off + word_cnt * 8 > payload.len() {
        return None;
    }
    store.arena.words.reserve(word_cnt);
    for _ in 0..word_cnt {
        let w = read_u64(&mut off)?;
        store.arena.words.push(w);
    }

    let eav_cnt = read_u32(&mut off)? as usize;
    if off + eav_cnt * 21 > payload.len() {
        return None;
    }
    let eav_off = off;
    off += eav_cnt * 21;

    // Parse optional SLWB1 blob metadata tail before applying EAV/AVE so BlobCatalog is populated.
    if off != payload.len() {
        if off + 9 > payload.len() || &payload[off..off + 5] != b"SLWB1" {
            return None;
        }
        off += 5;
        let nb = read_u32(&mut off)? as usize;
        for _ in 0..nb {
            if off + 53 > payload.len() { return None; }
            let root_hash: [u8; 32] = payload[off..off + 32].try_into().ok()?;
            off += 32;
            let total_len = read_u64(&mut off)?;
            let is_str = payload[off] != 0;
            off += 1;
            let refcount = read_u64(&mut off)?;
            let nc = read_u32(&mut off)? as usize;
            let mut chunks = Vec::with_capacity(nc);
            for _ in 0..nc {
                if off + 49 > payload.len() { return None; }
                let hash: [u8; 32] = payload[off..off + 32].try_into().ok()?;
                off += 32;
                let page_id = read_u64(&mut off)?;
                let raw_len = read_u32(&mut off)?;
                let stored_len = read_u32(&mut off)?;
                let codec = payload[off];
                off += 1;
                let frame_len = 13usize + (stored_len as usize) + 32usize;
                let span = ((frame_len + PAGE_SIZE - 1) / PAGE_SIZE).max(1) as u64;
                if page_id + span > *max_blob_end_page {
                    *max_blob_end_page = page_id + span;
                }
                let cm = BlobChunkMeta { hash, page_id, raw_len, stored_len, codec };
                if let Some((_, cnt)) = manifest.blobs.chunk_refs.get_mut(&hash) {
                    *cnt += 1;
                } else {
                    manifest.blobs.chunk_refs.insert(hash, (cm.clone(), 1));
                }
                chunks.push(cm);
            }
            if let Some(ex) = manifest.blobs.blobs.get_mut(&root_hash) {
                for cm in &chunks {
                    if let Some((_, cnt)) = manifest.blobs.chunk_refs.get_mut(&cm.hash) {
                        if *cnt > 1 { *cnt -= 1; }
                    }
                }
                ex.refcount += refcount;
            } else {
                manifest.blobs.blobs.insert(
                    root_hash,
                    BlobManifestEntry { root_hash, total_len, is_str, refcount, chunks },
                );
            }
        }
        if off != payload.len() {
            return None;
        }
    }

    let mut eav_off_cur = eav_off;
    let mut eav_batch = Vec::with_capacity(eav_cnt);
    let mut ave_batch = Vec::with_capacity(eav_cnt);
    let mut vae_batch = Vec::new();
    for _ in 0..eav_cnt {
        let e = read_u64(&mut eav_off_cur)?;
        let a = read_u32(&mut eav_off_cur)?;
        let v = read_u64(&mut eav_off_cur)?;
        let op = payload[eav_off_cur];
        eav_off_cur += 1;
        eav_batch.push(EavEntry { e, a, v, op });
        let sc = schema.get(a);
        let val = Val64 { raw: v };
        if !sc.noindex {
            let k16 = val64_to_key16(&store.arena, 0, val);
            ave_batch.push(AveEntry { a, key16: k16, e, v, op });
            if k16.bytes[15] >= 15 && (k16.bytes[0] == RANK_STR || k16.bytes[0] == RANK_BIN) {
                if let Some(bytes) = strata::canon_key::read_str_or_bin_bytes(&store.arena, 0, val) {
                    if op == OP_ASSERT {
                        manifest.long_keys.insert(a, k16.bytes[0], bytes, e, v);
                    } else if op == OP_RETRACT {
                        manifest.long_keys.remove(a, k16.bytes[0], &bytes, e);
                    }
                }
            }
        }
        if op == OP_RETRACT && val_tag(val) == ValTag::Ref44 && decode_ref44(val).0 == KIND_EXT {
            if let Some(bref) = read_blob_ref_from_arena(&store.arena, 0, val) {
                manifest.blobs.dec_ref(&bref.root_hash, false);
            }
        }
        if sc.is_ref {
            if let Some(vr) = decode_eid_from_store(store, val) {
                vae_batch.push(VaeEntry { v_ref: vr, a, e, op });
            }
        }
    }
    manifest.eav.apply_batch(eav_batch);
    manifest.ave.apply_batch(ave_batch);
    manifest.vae.apply_batch(vae_batch);
    Some(())
}

fn decode_eid_from_store(store: &StrataStore, v: Val64) -> Option<u64> {
    use strata::strata::StrataRef;
    use strata::val64::{ValTag, decode_i48, val_tag};
    match val_tag(v) {
        ValTag::I48 => {
            let i = decode_i48(v);
            if i >= 0 { Some(i as u64) } else { None }
        }
        ValTag::Ref44 => {
            let r = StrataRef { slot_base: 0, val: v };
            store.read_i64(r).and_then(|x| if x >= 0 { Some(x as u64) } else { None })
        }
        _ => None,
    }
}

pub struct WalReplayState {
    pub wal_cursor: u64,
    pub wal_seq: u64,
    pub last_wal_hash: [u8; 32],
    pub next_eid: u64,
    pub replayed_txs: u64,
    pub max_blob_end_page: u64,
}

/// Replay all contiguous valid WAL frames belonging to `wal_epoch` starting at page `wal_start_page`.
/// Stops cleanly at the first empty, mismatched-epoch, torn, or corrupted tail frame.
pub fn replay_wal(
    storage: &dyn Storage,
    wal_start_page: u64,
    wal_cap_pages: u64,
    wal_epoch: u64,
    initial_next_eid: u64,
    store: &mut StrataStore,
    schema: &mut SchemaRegistry,
    manifest: &mut Manifest,
) -> WalReplayState {
    let mut cursor = 0u64;
    let mut expected_seq = 1u64;
    let mut prev_hash = [0u8; 32];
    let mut next_eid = initial_next_eid;
    let mut replayed_txs = 0u64;
    let mut max_blob_end_page = 0u64;

    let mut page0 = [0u8; PAGE_SIZE];
    while cursor < wal_cap_pages {
        if storage.read_page(wal_start_page + cursor, &mut page0).is_err() {
            break;
        }
        let rem = wal_cap_pages - cursor;
        let hdr = match parse_wal_header_fields(&page0, wal_epoch, expected_seq, rem, wal_cap_pages) {
            Some(h) => h,
            None => break,
        };
        if hdr.prev_hash != prev_hash {
            break;
        }
        let n_pages = hdr.n_pages as usize;
        let payload_len = hdr.payload_len as usize;
        let total_len = WAL_HEADER_SIZE + payload_len;
        let mut buf = vec![0u8; n_pages * PAGE_SIZE];
        buf[..PAGE_SIZE].copy_from_slice(&page0);
        let mut read_ok = true;
        for p in 1..n_pages {
            let mut cont = [0u8; PAGE_SIZE];
            if storage.read_page(wal_start_page + cursor + (p as u64), &mut cont).is_err() {
                read_ok = false;
                break;
            }
            buf[p * PAGE_SIZE..(p + 1) * PAGE_SIZE].copy_from_slice(&cont);
        }
        if !read_ok {
            break;
        }
        let mut stored_hash = [0u8; 32];
        stored_hash.copy_from_slice(&buf[32..64]);
        buf[32..64].fill(0);
        let actual_hash = blake3_hash(&buf[..total_len]);
        if actual_hash != stored_hash {
            break;
        }
        let payload = &buf[WAL_HEADER_SIZE..total_len];
        if apply_wal_payload(payload, store, schema, manifest, &mut max_blob_end_page).is_none() {
            break;
        }
        cursor += n_pages as u64;
        expected_seq += 1;
        prev_hash = stored_hash;
        next_eid = hdr.next_eid;
        replayed_txs += 1;
    }

    WalReplayState {
        wal_cursor: cursor,
        wal_seq: expected_seq - 1,
        last_wal_hash: prev_hash,
        next_eid,
        replayed_txs,
        max_blob_end_page,
    }
}

/// Verify BLAKE3 checksums and hash-chain integrity across all `expected_txs`
/// active WAL frames in the current `wal_epoch`.
pub fn verify_wal_frames(
    storage: &dyn Storage,
    wal_start_page: u64,
    wal_cap_pages: u64,
    wal_epoch: u64,
    expected_txs: u64,
) -> Result<(), StorageError> {
    if expected_txs == 0 {
        return Ok(());
    }
    let mut cursor = 0u64;
    let mut prev_hash = [0u8; 32];
    let mut page0 = [0u8; PAGE_SIZE];
    for seq in 1..=expected_txs {
        storage.read_page(wal_start_page + cursor, &mut page0)?;
        let rem = wal_cap_pages.saturating_sub(cursor);
        let hdr = parse_wal_header_fields(&page0, wal_epoch, seq, rem, wal_cap_pages)
            .ok_or(StorageError::ChecksumMismatch)?;
        if hdr.prev_hash != prev_hash {
            return Err(StorageError::ChecksumMismatch);
        }
        let n_pages = hdr.n_pages as usize;
        let total_len = WAL_HEADER_SIZE + (hdr.payload_len as usize);
        let mut buf = vec![0u8; n_pages * PAGE_SIZE];
        buf[..PAGE_SIZE].copy_from_slice(&page0);
        for p in 1..n_pages {
            let mut cont = [0u8; PAGE_SIZE];
            storage.read_page(wal_start_page + cursor + (p as u64), &mut cont)?;
            buf[p * PAGE_SIZE..(p + 1) * PAGE_SIZE].copy_from_slice(&cont);
        }
        let mut stored_hash = [0u8; 32];
        stored_hash.copy_from_slice(&buf[32..64]);
        buf[32..64].fill(0);
        if blake3_hash(&buf[..total_len]) != stored_hash {
            return Err(StorageError::ChecksumMismatch);
        }
        prev_hash = stored_hash;
        cursor += n_pages as u64;
    }
    Ok(())
}
