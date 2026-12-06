use slate::blob::BLOB_DEFAULT_CHUNK_SIZE;
use slate::storage::{FileStorage, MemStorage, Storage, StorageError};
use slate::{
    AttrSchema, Cardinality, FindExpr, PredOp, PullAttr, PullSpec, Query, QueryVal, SlateDb,
    SlateError, Term, TxBuilder, UniqueMode, ValueType, Var,
};

#[test]
fn test_m6_blob_auto_tiering_streaming_range_dedup_and_quarantine() {
    let mut db = SlateDb::open_in_memory().unwrap();
    let aid_body = db
        .define_attr(
            ":doc/body",
            AttrSchema {
                value_type: ValueType::Str,
                cardinality: Cardinality::One,
                unique: UniqueMode::None,
                noindex: true,
                is_ref: false,
            },
        )
        .unwrap();
    let _ = aid_body;

    // 1) Auto-tiering (> 4096 bytes) via TxBuilder
    let big_text = "ABCD1234".repeat(1200); // 9600 bytes (> 4096B)
    let e1 = db.alloc_eid();
    db.transact(
        TxBuilder::new()
            .assert(slate::EntityArg::Id(e1), ":doc/title", "BigDoc")
            .assert(slate::EntityArg::Id(e1), ":doc/body", big_text.clone()),
    )
    .unwrap();
    assert_eq!(db.manifest.blobs.blobs.len(), 1);
    assert_eq!(
        db.get_blob_range(e1, ":doc/body", 0, big_text.len()).unwrap(),
        big_text.as_bytes()
    );
    assert_eq!(
        db.get_blob_range(e1, ":doc/body", 100, 32).unwrap(),
        &big_text.as_bytes()[100..132]
    );

    // 2) Streaming multi-chunk (> 256 KiB) put_blob_datom + partial byte-range read across chunk boundary
    let mut multi_chunk = Vec::with_capacity(BLOB_DEFAULT_CHUNK_SIZE * 2 + 5000);
    for i in 0..(BLOB_DEFAULT_CHUNK_SIZE * 2 + 5000) {
        multi_chunk.push(((i * 31 + 7) & 0xFF) as u8);
    }
    let e2 = db.alloc_eid();
    let mut reader = std::io::Cursor::new(multi_chunk.as_slice());
    db.put_blob_datom(e2, ":doc/bin", &mut reader, false).unwrap();

    // Read across the 256 KiB boundary [262100 .. 262200)
    let cross = db.get_blob_range(e2, ":doc/bin", 262_100, 100).unwrap();
    assert_eq!(cross.as_slice(), &multi_chunk[262_100..262_200]);

    // 3) Content-addressed deduplication: identical big_text on e3 shares the exact same BlobManifestEntry (refcount = 2)
    let e3 = db.alloc_eid();
    db.transact(TxBuilder::new().assert(slate::EntityArg::Id(e3), ":doc/body", big_text.clone()))
        .unwrap();
    let root_hash = db.manifest.blobs.blobs.keys().find(|h| {
        db.manifest.blobs.blobs[*h].total_len == big_text.len() as u64
    }).copied().unwrap();
    assert_eq!(db.manifest.blobs.blobs[&root_hash].refcount, 2);

    // 4) Pull works transparently on tiered blobs
    let (out_store, pulled) = db
        .pull(
            e1,
            &PullSpec {
                attrs: vec![
                    PullAttr::Field { attr: ":doc/title".into(), alias: None, default: None },
                    PullAttr::Field { attr: ":doc/body".into(), alias: None, default: None },
                ],
            },
        )
        .unwrap();
    let body_ref = out_store.record_get(pulled, b":doc/body").unwrap();
    assert_eq!(out_store.read_bytes(body_ref).unwrap(), big_text.as_bytes());

    // 5) Retract e1 -> refcount drops to 1 (blob stays live for e3!)
    db.transact(TxBuilder::new().retract_entity(slate::EntityArg::Id(e1)))
        .unwrap();
    assert_eq!(db.manifest.blobs.blobs[&root_hash].refcount, 1);
    assert_eq!(
        db.get_blob_range(e3, ":doc/body", 0, big_text.len()).unwrap(),
        big_text.as_bytes()
    );

    // 6) Retract e3 -> refcount drops to 0 -> chunk enters quarantine -> flush_and_commit x2 reclaims
    let dead_chunk_page = db.manifest.blobs.blobs[&root_hash].chunks[0].page_id;
    db.transact(TxBuilder::new().retract_entity(slate::EntityArg::Id(e3)))
        .unwrap();
    assert!(!db.manifest.blobs.blobs.contains_key(&root_hash));
    assert!(db.manifest.blobs.quarantine.iter().any(|&(p, _, _)| p == dead_chunk_page));
    db.flush_and_commit().unwrap();
    assert!(db.manifest.blobs.quarantine.is_empty());
    assert!(db.manifest.quarantine_extents.iter().any(|&(p, s)| p <= dead_chunk_page && dead_chunk_page < p + s));
    db.flush_and_commit().unwrap();
    assert!(!db.manifest.quarantine_extents.iter().any(|&(p, s)| p <= dead_chunk_page && dead_chunk_page < p + s));
    assert!(!db.manifest.free_extents.is_empty());
    db.verify_all_checksums().unwrap();
}

#[test]
fn test_m6_blob_wal_crash_recovery_and_tamper_detection() {
    let dir = std::env::temp_dir().join(format!("slate_m6_blob_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("blob.slate");

    let payload = "Z".repeat(600_000); // > 2 chunks, highly RLE compressible!
    let eid;
    {
        let st = FileStorage::open(&path).unwrap();
        let mut db = SlateDb::open(st).unwrap();
        eid = db.alloc_eid();
        let mut cursor = std::io::Cursor::new(payload.as_bytes());
        // Commit ONLY to WAL (no flush_and_commit) to test WAL SLWB1 crash recovery!
        db.put_blob_datom(eid, ":blob/data", &mut cursor, true).unwrap();
        // Verify RLE compressed stored_len is way smaller than 600 KB
        let ent = db.manifest.blobs.blobs.values().next().unwrap();
        let total_stored: u32 = ent.chunks.iter().map(|c| c.stored_len).sum();
        assert!(total_stored < 20_000, "expected RLE compression, got {total_stored}");
    }

    // Reopen from FileStorage -> WAL replay restores BlobCatalog + BlobRef + next_page!
    {
        let st = FileStorage::open(&path).unwrap();
        let mut db = SlateDb::open(st).unwrap();
        db.verify_all_checksums().unwrap();
        let got = db.get_blob_range(eid, ":blob/data", 0, payload.len()).unwrap();
        assert_eq!(got, payload.as_bytes());

        // Checkpoint & reopen again (Manifest SLBLB1 persistence)
        db.flush_and_commit().unwrap();
    }
    {
        let st = FileStorage::open(&path).unwrap();
        let mut db = SlateDb::open(st).unwrap();
        db.verify_all_checksums().unwrap();
        assert_eq!(
            db.get_blob_range(eid, ":blob/data", 250_000, 1000).unwrap(),
            &payload.as_bytes()[250_000..251_000]
        );

        // Corrupt the first chunk page on disk -> verify_all_checksums catches it!
        let chunk_page = db.manifest.blobs.chunk_refs.values().next().unwrap().0.page_id;
        let mut page = [0u8; 4096];
        db.storage.read_page(chunk_page, &mut page).unwrap();
        page[20] ^= 0xFF;
        db.storage.write_page(chunk_page, &page).unwrap();
        assert!(matches!(
            db.verify_all_checksums(),
            Err(SlateError::Storage(StorageError::ChecksumMismatch))
        ));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn test_m6_long_key_prefix_index_exact_order_and_reopen() {
    let mut mem = MemStorage::new();
    let mut eid_list = Vec::new();
    {
        let mut db = SlateDb::open(mem).unwrap();
        db.define_attr(
            ":obj/key",
            AttrSchema {
                value_type: ValueType::Str,
                cardinality: Cardinality::One,
                unique: UniqueMode::Identity,
                noindex: false,
                is_ref: false,
            },
        )
        .unwrap();

        // Insert 2,000 deep S3-style keys sharing the exact same 24-byte prefix!
        // ("/tenant-9988/bucket-a/...") exceeds CollationKey16's 14-byte inline prefix.
        let mut tx = TxBuilder::new();
        for i in (0..2000).rev() {
            let e = db.alloc_eid();
            let shard = if i % 20 == 0 { "hot-shard" } else { "cold-shard" };
            let key = format!("/tenant-9988/bucket-a/{shard}/sub/{i:05}/data.parquet");
            tx.push_assert(slate::EntityArg::Id(e), ":obj/key", key);
            if shard == "hot-shard" {
                eid_list.push(e);
            }
        }
        db.transact(tx).unwrap();

        // Exact >14B prefix scan via list_prefix
        let hits = db
            .list_prefix(":obj/key", "/tenant-9988/bucket-a/hot-shard/sub/", 50)
            .unwrap();
        assert_eq!(hits.len(), 50);
        // Must be strictly sorted in full UTF-8 lexicographical order!
        for i in 1..hits.len() {
            assert!(hits[i - 1].1 < hits[i].1, "out of order at {i}");
        }
        assert_eq!(hits[0].1, "/tenant-9988/bucket-a/hot-shard/sub/00000/data.parquet");
        assert_eq!(hits[1].1, "/tenant-9988/bucket-a/hot-shard/sub/00020/data.parquet");

        // Datalog PredOp::StrStartsWith uses LongKeyIndex directly!
        let q = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
            .where_pat(Term::Var(Var(0)), ":obj/key", Term::Var(Var(1)))
            .where_pred(
                PredOp::StrStartsWith,
                Term::Var(Var(1)),
                Term::Const(QueryVal::Str("/tenant-9988/bucket-a/hot-shard/sub/001".to_string())),
            );
        let (res_store, rel_ref) = db.query(&q, &[]).unwrap();
        // 00100, 00120, 00140, 00160, 00180 -> 5 matches!
        assert_eq!(res_store.vec_len(rel_ref), Some(5));

        // Flush to Manifest (SLLPK1 front-compressed) + test compact_scrub + reopen
        db.flush_and_commit().unwrap();
        db.compact_scrub().unwrap();
        mem = db.storage;
    }

    let db2 = SlateDb::open(mem).unwrap();
    db2.verify_all_checksums().unwrap();
    let hits2 = db2
        .list_prefix(":obj/key", "/tenant-9988/bucket-a/hot-shard/sub/", 100)
        .unwrap();
    assert_eq!(hits2.len(), 100);
    assert_eq!(hits2[99].1, "/tenant-9988/bucket-a/hot-shard/sub/01980/data.parquet");
}

#[test]
fn test_m6_blob_unique_lookup_rollback_secure_wipe_and_strata_tiering() {
    use slate::EntityArg;
    use slate::group_commit::GroupCommitDb;
    use strata::strata::StrataStore;

    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(
        ":doc/uniq_body",
        AttrSchema {
            value_type: ValueType::Str,
            cardinality: Cardinality::One,
            unique: UniqueMode::Identity,
            noindex: false,
            is_ref: false,
        },
    )
    .unwrap();
    db.define_attr(
        ":doc/tag",
        AttrSchema {
            value_type: ValueType::Str,
            cardinality: Cardinality::One,
            unique: UniqueMode::Value,
            noindex: false,
            is_ref: false,
        },
    )
    .unwrap();

    let big_a = "SECRET_PII_".repeat(500); // 5500 bytes (> 4096B)
    let big_b = "OTHER_BLOB_".repeat(500);
    let e1 = db.alloc_eid();
    db.transact(
        TxBuilder::new()
            .assert(EntityArg::Id(e1), ":doc/uniq_body", big_a.clone())
            .assert(EntityArg::Id(e1), ":doc/tag", "t1"),
    )
    .unwrap();

    // 1) Duplicate > 4 KB value on :db/unique :identity must fail with UniqueConflict!
    let e2 = db.alloc_eid();
    let err = db
        .transact(TxBuilder::new().assert(EntityArg::Id(e2), ":doc/uniq_body", big_a.clone()))
        .unwrap_err();
    assert!(matches!(err, SlateError::UniqueConflict { .. }));

    // 2) Failed tx rollback: stage big_b on op #1, fail on op #2 (:doc/tag "t1" unique conflict)
    //    -> big_b must NOT leak in BlobCatalog!
    let e3 = db.alloc_eid();
    let err2 = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::Id(e3), ":doc/uniq_body", big_b.clone())
                .assert(EntityArg::Id(e3), ":doc/tag", "t1"),
        )
        .unwrap_err();
    assert!(matches!(err2, SlateError::UniqueConflict { .. }));
    assert_eq!(db.manifest.blobs.blobs.len(), 1);
    assert!(db.pending_wal_blobs.is_empty());

    // 3) EntityArg::Lookup on > 4 KB value resolves e1 cleanly
    db.transact(TxBuilder::new().assert(
        EntityArg::lookup(":doc/uniq_body", big_a.clone()),
        ":doc/note",
        "found-by-blob-lookup",
    ))
    .unwrap();
    let aid_note = db.attr_id(":doc/note").unwrap();
    assert_eq!(db.scan_eav(e1, Some(aid_note)).unwrap().len(), 1);

    // 4) transact_strata auto-tiers > 4 KB KIND_STR from external StrataStore
    let mut ext = StrataStore::new();
    let k_body = ext.str_bytes(big_b.as_bytes()).unwrap();
    let k_tag = ext.str_bytes(b"t2").unwrap();
    let rec = ext
        .record_new(&[(b":doc/uniq_body", k_body), (b":doc/tag", k_tag)])
        .unwrap();
    let (eids, _) = db.transact_strata(&ext, rec).unwrap();
    assert_eq!(db.manifest.blobs.blobs.len(), 2);
    assert_eq!(
        db.get_blob_range(eids[0], ":doc/uniq_body", 0, 11).unwrap(),
        b"OTHER_BLOB_"
    );

    // 5) RetractSecure wipes the > 4 KB secret blob pages on disk!
    let secret_chunk_page = db
        .manifest
        .blobs
        .blobs
        .values()
        .find(|b| b.total_len == big_a.len() as u64)
        .unwrap()
        .chunks[0]
        .page_id;
    db.transact(TxBuilder::new().retract_secure(EntityArg::Id(e1)))
        .unwrap();
    let mut wiped = [0xAAu8; 4096];
    db.storage.read_page(secret_chunk_page, &mut wiped).unwrap();
    assert!(wiped.iter().all(|&b| b == 0), "secret blob page was not cryptographically wiped!");
    db.verify_all_checksums().unwrap();

    // 6) GroupCommitDb background checkpoint preserves LongKeyIndex and BlobCatalog across reopen!
    let dir = std::env::temp_dir().join(format!("slate_m6_gc_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("gc.slate");
    {
        let st = FileStorage::open(&path).unwrap();
        let db_inner = SlateDb::open(st).unwrap();
        let gc = GroupCommitDb::new(db_inner);
        let big_gc = "GROUP_COMMIT_BLOB_".repeat(400);
        let mut tx = TxBuilder::new();
        tx.push_assert(EntityArg::Id(10), ":gc/path", "/tenant-1/bucket-z/deep-dir/file-a.parquet");
        tx.push_assert(EntityArg::Id(10), ":gc/blob", big_gc.clone());
        gc.transact(tx).unwrap();
        gc.flush_and_commit().unwrap();
    }
    {
        let st = FileStorage::open(&path).unwrap();
        let db_reopen = SlateDb::open(st).unwrap();
        db_reopen.verify_all_checksums().unwrap();
        let hits = db_reopen
            .list_prefix(":gc/path", "/tenant-1/bucket-z/deep-dir/", 10)
            .unwrap();
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].1, "/tenant-1/bucket-z/deep-dir/file-a.parquet");
        let got_blob = db_reopen.get_blob_range(10, ":gc/blob", 0, 18).unwrap();
        assert_eq!(got_blob, b"GROUP_COMMIT_BLOB_");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
