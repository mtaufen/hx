use slate::block::PAGE_SIZE;
use slate::query_ast::{
    Bind, FindExpr, OrderDir, PredOp, Query, QueryVal, RuleDef, RuleSet, Term, Var, WhereClause,
};
use slate::column::{
    CODEC_DELTA_DOD, CODEC_DICT_RLE, CODEC_FOR_BITPACK, CODEC_GORILLA_XOR, decode_column_u64,
    encode_best_u64, encode_dict_rle_u64, encode_dod_u64, encode_for_u64, encode_gorilla_u64,
    encode_raw_u64, zigzag_decode, zigzag_encode,
};
use slate::roaring::RoaringBitmap;
use slate::schema::{AttrSchema, Cardinality, UniqueMode, ValueType};
use slate::storage::{FaultySimStorage, FileStorage, Storage};
use slate::{EntityArg, PullSpec, QueryScratch, SlateDb, SlateError, TxBuilder, TxVal};
use strata::strata::{StrataRef, StrataStore};
use strata::wire::{WireBudget, WireIntegrityMode};

fn read_str(store: &StrataStore, r: StrataRef) -> String {
    let b = store.read_bytes(r).expect("bytes");
    String::from_utf8(b).expect("utf8")
}

#[test]
fn test_tx_schema_unique_cardinality_lookup_and_retract() {
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(
        ":user/email",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
    );
    db.define_attr(
        ":user/code",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Value),
    );
    db.define_attr(":user/name", AttrSchema::new(ValueType::Str));
    db.define_attr(":user/age", AttrSchema::new(ValueType::Int));
    db.define_attr(
        ":user/tag",
        AttrSchema::new(ValueType::Str).cardinality(Cardinality::Many),
    );
    db.define_attr(
        ":user/friend",
        AttrSchema::new(ValueType::Ref).cardinality(Cardinality::Many),
    );

    let r1 = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::Temp(-1), ":user/email", "alice@ex.com")
                .assert(EntityArg::Temp(-1), ":user/code", "C1")
                .assert(EntityArg::Temp(-1), ":user/name", "Alice")
                .assert(EntityArg::Temp(-1), ":user/age", 30)
                .assert(EntityArg::Temp(-1), ":user/tag", "rust")
                .assert(EntityArg::Temp(-1), ":user/tag", "db")
                .assert(EntityArg::Temp(-2), ":user/email", "bob@ex.com")
                .assert(EntityArg::Temp(-2), ":user/code", "C2")
                .assert(EntityArg::Temp(-2), ":user/name", "Bob")
                .assert(EntityArg::Temp(-2), ":user/age", 25)
                .assert(
                    EntityArg::Temp(-1),
                    ":user/friend",
                    TxVal::Ref(EntityArg::Temp(-2)),
                ),
        )
        .unwrap();

    let alice = r1.tempids[&-1];
    let bob = r1.tempids[&-2];
    assert_ne!(alice, bob);

    // Upsert via :db/unique :identity + :db/cardinality :one auto-retract
    let r2 = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::Temp(-10), ":user/email", "alice@ex.com")
                .assert(EntityArg::Temp(-10), ":user/age", 31),
        )
        .unwrap();
    assert_eq!(r2.tempids[&-10], alice);
    assert_eq!(r2.datoms_retracted, 1);

    // Verify :db/unique :value rejects duplicates on different entities
    let err = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::lookup(":user/email", "bob@ex.com"), ":user/code", "C1"),
        )
        .unwrap_err();
    assert!(matches!(err, SlateError::UniqueConflict { .. }));

    // Query Alice's updated age & tags
    let q_age = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::val(alice), ":user/age", Term::var(0));
    let (s, root) = db.query(&q_age, &[]).unwrap();
    assert_eq!(s.read_i64(root), Some(31));

    let q_tags = Query::find_coll(FindExpr::Var(Var(0)))
        .where_pat(Term::val(alice), ":user/tag", Term::var(0));
    let (ts, troot) = db.query(&q_tags, &[]).unwrap();
    let n = ts.vec_len(troot).unwrap();
    let mut tags: Vec<String> = (0..n)
        .map(|i| read_str(&ts, ts.vec_get(troot, i).unwrap()))
        .collect();
    tags.sort();
    assert_eq!(tags, vec!["db", "rust"]);

    // Retract Bob entity -> cleans up Alice's incoming :user/friend ref via VAE
    db.transact(TxBuilder::new().retract_entity(EntityArg::Id(bob)))
        .unwrap();
    let q_friends = Query::find_coll(FindExpr::Var(Var(0)))
        .where_pat(Term::val(alice), ":user/friend", Term::var(0));
    let (fs, froot) = db.query(&q_friends, &[]).unwrap();
    assert_eq!(fs.vec_len(froot), Some(0));
}

#[test]
fn test_transact_strata_and_pull_roundtrip_and_wire() {
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(
        ":org/slug",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
    );
    db.define_attr(":org/name", AttrSchema::new(ValueType::Str));
    db.define_attr(":emp/name", AttrSchema::new(ValueType::Str));
    db.define_attr(":emp/org", AttrSchema::new(ValueType::Ref));
    db.define_attr(
        ":emp/id",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
    );

    let mut ext = StrataStore::new();
    let s_slug = ext.str_bytes(b"acme").unwrap();
    let s_oname = ext.str_bytes(b"Acme Corp").unwrap();
    let org_rec = ext
        .record_new(&[(b":org/slug", s_slug), (b":org/name", s_oname)])
        .unwrap();
    let s_id1 = ext.str_bytes(b"e1").unwrap();
    let s_n1 = ext.str_bytes(b"Alice").unwrap();
    let e1 = ext
        .record_new(&[
            (b":emp/id", s_id1),
            (b":emp/name", s_n1),
            (b":emp/org", org_rec),
        ])
        .unwrap();
    let s_id2 = ext.str_bytes(b"e2").unwrap();
    let s_n2 = ext.str_bytes(b"Bob").unwrap();
    let e2 = ext
        .record_new(&[
            (b":emp/id", s_id2),
            (b":emp/name", s_n2),
            (b":emp/org", org_rec),
        ])
        .unwrap();
    let batch = ext.vec_from_slice(&[e1, e2]).unwrap();
    ext.freeze();

    let (eids, rep) = db.transact_strata(&ext, batch).unwrap();
    assert_eq!(eids.len(), 2);
    assert!(rep.datoms_asserted >= 6);

    // Find org eid and pull with ReverseRef!
    let q_org = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(0), ":org/slug", Term::val("acme"));
    let (os, oroot) = db.query(&q_org, &[]).unwrap();
    let org_eid = os.read_i64(oroot).unwrap() as u64;

    let spec = PullSpec::new()
        .with_id()
        .field(":org/name")
        .reverse_ref(
            ":emp/org",
            ":org/employees",
            PullSpec::new().field(":emp/name").field_default(":emp/title", "Engineer"),
        );
    let (mut pstore, proot) = db.pull(org_eid, &spec).unwrap();
    assert_eq!(
        read_str(&pstore, pstore.record_get(proot, b":org/name").unwrap()),
        "Acme Corp"
    );
    let emps = pstore.record_get(proot, b":org/employees").unwrap();
    assert_eq!(pstore.vec_len(emps), Some(2));
    let emp0 = pstore.vec_get(emps, 0).unwrap();
    assert_eq!(
        read_str(&pstore, pstore.record_get(emp0, b":emp/title").unwrap()),
        "Engineer"
    );

    // Export pull result to STRATA01 wire format and verify Merkle integrity!
    let merkle1 = pstore.merkle_hash(proot).unwrap();
    let wire = pstore
        .export_wire_with_mode(proot, WireIntegrityMode::FullMerkleAndMac)
        .unwrap();
    let (dec, dec_root, dec_merkle, _) = StrataStore::import_wire(
        &wire,
        WireBudget {
            max_expanded_nodes: 10_000,
            max_depth: 64,
            max_arena_words: 100_000,
        },
    )
    .unwrap();
    assert_eq!(merkle1, dec_merkle);
    assert_eq!(
        read_str(&dec, dec.record_get(dec_root, b":org/name").unwrap()),
        "Acme Corp"
    );
}

#[test]
fn test_datalog_joins_pushdown_negation_aggregates_and_rules() {
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(":person/name", AttrSchema::new(ValueType::Str));
    db.define_attr(":person/dept", AttrSchema::new(ValueType::Str));
    db.define_attr(":person/salary", AttrSchema::new(ValueType::Int));
    db.define_attr(":person/banned", AttrSchema::new(ValueType::Bool));
    db.define_attr(":edge/to", AttrSchema::new(ValueType::Ref).cardinality(Cardinality::Many));

    let rep = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::Temp(-1), ":person/name", "Alice")
                .assert(EntityArg::Temp(-1), ":person/dept", "eng")
                .assert(EntityArg::Temp(-1), ":person/salary", 120)
                .assert(EntityArg::Temp(-2), ":person/name", "Alan")
                .assert(EntityArg::Temp(-2), ":person/dept", "eng")
                .assert(EntityArg::Temp(-2), ":person/salary", 100)
                .assert(EntityArg::Temp(-3), ":person/name", "Bob")
                .assert(EntityArg::Temp(-3), ":person/dept", "sales")
                .assert(EntityArg::Temp(-3), ":person/salary", 90)
                .assert(EntityArg::Temp(-3), ":person/banned", true)
                .assert(EntityArg::Temp(-4), ":person/name", "Carol")
                .assert(EntityArg::Temp(-4), ":person/dept", "sales")
                .assert(EntityArg::Temp(-4), ":person/salary", 110)
                // Graph edges: -1 -> -2 -> -4 -> -3
                .assert(EntityArg::Temp(-1), ":edge/to", TxVal::Ref(EntityArg::Temp(-2)))
                .assert(EntityArg::Temp(-2), ":edge/to", TxVal::Ref(EntityArg::Temp(-4)))
                .assert(EntityArg::Temp(-4), ":edge/to", TxVal::Ref(EntityArg::Temp(-3))),
        )
        .unwrap();

    let n1 = rep.tempids[&-1];
    let n3 = rep.tempids[&-3];

    // 1. Prefix push-down + Not + OrderBy
    let q1 = Query::find_rel(vec![FindExpr::Var(Var(1)), FindExpr::Var(Var(2))])
        .where_pat(Term::var(0), ":person/name", Term::var(1))
        .where_pat(Term::var(0), ":person/salary", Term::var(2))
        .where_pred(PredOp::StrStartsWith, Term::var(1), Term::val("Al"))
        .where_pred(PredOp::Ge, Term::var(2), Term::val(100))
        .where_not(vec![WhereClause::Pattern {
            e: Term::var(0),
            a: ":person/banned".into(),
            v: Term::val(true),
        }])
        .order_by(Var(2), OrderDir::Asc);
    let (s1, r1) = db.query(&q1, &[]).unwrap();
    assert_eq!(s1.vec_len(r1), Some(2));
    let row0 = s1.vec_get(r1, 0).unwrap();
    assert_eq!(read_str(&s1, s1.vec_get(row0, 0).unwrap()), "Alan");
    assert_eq!(s1.read_i64(s1.vec_get(row0, 1).unwrap()), Some(100));

    // 2. Grouped aggregation (avg salary & headcount by dept)
    let q_agg = Query::find_rel(vec![
        FindExpr::Var(Var(1)),
        FindExpr::Count(Var(0)),
        FindExpr::Sum(Var(2)),
    ])
    .where_pat(Term::var(0), ":person/dept", Term::var(1))
    .where_pat(Term::var(0), ":person/salary", Term::var(2))
    .order_by(Var(1), OrderDir::Asc);
    let (sa, ra) = db.query(&q_agg, &[]).unwrap();
    assert_eq!(sa.vec_len(ra), Some(2));
    let eng_row = sa.vec_get(ra, 0).unwrap();
    assert_eq!(read_str(&sa, sa.vec_get(eng_row, 0).unwrap()), "eng");
    assert_eq!(sa.read_i64(sa.vec_get(eng_row, 1).unwrap()), Some(2));
    assert_eq!(sa.read_i64(sa.vec_get(eng_row, 2).unwrap()), Some(220));

    // 3. Stratified recursive reachability + negation (reachable and NOT banned)
    let rules = RuleSet::new()
        .add(RuleDef {
            name: "reach".into(),
            head_vars: vec![Var(0), Var(1)],
            body: vec![WhereClause::Pattern {
                e: Term::var(0),
                a: ":edge/to".into(),
                v: Term::var(1),
            }],
        })
        .add(RuleDef {
            name: "reach".into(),
            head_vars: vec![Var(0), Var(2)],
            body: vec![
                WhereClause::RuleCall {
                    name: "reach".into(),
                    args: vec![Term::var(0), Term::var(1)],
                },
                WhereClause::Pattern {
                    e: Term::var(1),
                    a: ":edge/to".into(),
                    v: Term::var(2),
                },
            ],
        })
        .add(RuleDef {
            name: "safe_reach".into(),
            head_vars: vec![Var(0), Var(1)],
            body: vec![
                WhereClause::RuleCall {
                    name: "reach".into(),
                    args: vec![Term::var(0), Term::var(1)],
                },
                WhereClause::Not(vec![WhereClause::Pattern {
                    e: Term::var(1),
                    a: ":person/banned".into(),
                    v: Term::val(true),
                }]),
            ],
        });

    let q_reach = Query::find_coll(FindExpr::Var(Var(1)))
        .with_rules(rules)
        .where_rule("safe_reach", vec![Term::var(0), Term::var(1)]);
    let prep = db.prepare(&q_reach);
    let mut scratch = QueryScratch::new();
    let (sr, rr) = prep
        .execute(&db, &[Bind::Scalar(Var(0), QueryVal::UInt(n1))], &mut scratch)
        .unwrap();
    let count = sr.vec_len(rr).unwrap();
    let reached: Vec<u64> = (0..count)
        .map(|i| sr.read_i64(sr.vec_get(rr, i).unwrap()).unwrap() as u64)
        .collect();
    assert_eq!(count, 2); // n2 and n4, excluding banned n3!
    assert!(!reached.contains(&n3));

    // 4. Reject unstratifiable cycle through negation
    let bad_rules = RuleSet::new().add(RuleDef {
        name: "paradox".into(),
        head_vars: vec![Var(0)],
        body: vec![
            WhereClause::Pattern {
                e: Term::var(0),
                a: ":person/name".into(),
                v: Term::Wildcard,
            },
            WhereClause::Not(vec![WhereClause::RuleCall {
                name: "paradox".into(),
                args: vec![Term::var(0)],
            }]),
        ],
    });
    let q_bad = Query::find_coll(FindExpr::Var(Var(0)))
        .with_rules(bad_rules)
        .where_rule("paradox", vec![Term::var(0)]);
    let err = match db.query(&q_bad, &[]) {
        Err(e) => e,
        Ok(_) => panic!("expected UnstratifiableRules error"),
    };
    assert!(matches!(err, SlateError::UnstratifiableRules(_)));
}

#[test]
fn test_mvcc_snapshot_and_secure_scrub_and_persistence() {
    let tmp_path = std::env::temp_dir().join(format!("slate_test_{}.db", std::process::id()));
    let _ = std::fs::remove_file(&tmp_path);

    let secret_str = "TOP_SECRET_API_KEY_9988776655";
    {
        let storage = FileStorage::open(&tmp_path).unwrap();
        let mut db = SlateDb::open(storage).unwrap();
        db.define_attr(":item/name", AttrSchema::new(ValueType::Str));
        db.define_attr(":item/secret", AttrSchema::new(ValueType::Str));

        let rep = db
            .transact(
                TxBuilder::new()
                    .assert(EntityArg::Temp(-1), ":item/name", "public")
                    .assert(EntityArg::Temp(-2), ":item/name", "ephemeral")
                    .assert(EntityArg::Temp(-2), ":item/secret", secret_str),
            )
            .unwrap();
        let sec_eid = rep.tempids[&-2];

        // Take MVCC snapshot BEFORE normal update, verify snapshot isolation across transactions
        let snap = db.snapshot();
        let pub_eid = rep.tempids[&-1];
        let q_pub = Query::find_scalar(FindExpr::Var(Var(0)))
            .where_pat(Term::val(pub_eid), ":item/name", Term::var(0));
        db.transact(TxBuilder::new().assert(EntityArg::Id(pub_eid), ":item/name", "public_v2"))
            .unwrap();
        let (ss, sr) = snap.query(&db.storage, &q_pub, &[]).unwrap();
        assert_eq!(read_str(&ss, sr), "public");
        let (ls, lr_pub) = db.query(&q_pub, &[]).unwrap();
        assert_eq!(read_str(&ls, lr_pub), "public_v2");

        // Now verify secure retract + scrub destroys secret from disk completely
        let q_sec = Query::find_scalar(FindExpr::Var(Var(0)))
            .where_pat(Term::val(sec_eid), ":item/secret", Term::var(0));
        let del_rep = db
            .transact(TxBuilder::new().retract_secure(EntityArg::Id(sec_eid)))
            .unwrap();
        assert!(del_rep.scrubbed);

        // Live DB no longer sees secret AND storage checksums pass
        let (_, lr) = db.query(&q_sec, &[]).unwrap();
        assert!(lr.val == strata::val64::val_nil());
        db.verify_all_checksums().unwrap();
    }

    // Check raw file bytes on disk: secret_str must be completely wiped!
    let raw_bytes = std::fs::read(&tmp_path).unwrap();
    assert!(
        !raw_bytes.windows(secret_str.len()).any(|w| w == secret_str.as_bytes()),
        "secret bytes persisted in raw disk image after secure_scrub!"
    );

    // Reopen persisted file DB and verify surviving entity & checksums
    {
        let storage = FileStorage::open(&tmp_path).unwrap();
        let db = SlateDb::open(storage).unwrap();
        db.verify_all_checksums().unwrap();
        let q = Query::find_coll(FindExpr::Var(Var(0)))
            .where_pat(Term::Wildcard, ":item/name", Term::var(0));
        let (s, r) = db.query(&q, &[]).unwrap();
        assert_eq!(s.vec_len(r), Some(1));
        assert_eq!(read_str(&s, s.vec_get(r, 0).unwrap()), "public_v2");
    }

    let _ = std::fs::remove_file(&tmp_path);
}

#[test]
fn test_faulty_sim_storage_crash_and_corruption_recovery() {
    // 1. Commit initial state, then simulate a crash mid-commit (drop unflushed writes)
    let mut sim = FaultySimStorage::new(12345);
    {
        let mut db = SlateDb::open(sim).unwrap();
        db.define_attr(":k/v", AttrSchema::new(ValueType::Int));
        db.transact(
            TxBuilder::new().assert(EntityArg::Temp(-1), ":k/v", 100),
        )
        .unwrap();
        sim = db.storage;
    }

    // Corrupt superblock slot 0 (even) -> slot 1 (odd, seq=1) must recover cleanly!
    let mut bad = [0xAAu8; PAGE_SIZE];
    sim.write_page(0, &bad).unwrap();
    sim.sync().unwrap();

    let mut db2 = SlateDb::open(sim).unwrap();
    assert_eq!(db2.commit_seq(), 1);
    let q = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::Wildcard, ":k/v", Term::var(0));
    let (s, r) = db2.query(&q, &[]).unwrap();
    assert_eq!(s.read_i64(r), Some(100));

    // Commit a second transaction, then test crash rollback of unflushed writes
    db2.transact(TxBuilder::new().assert(EntityArg::Temp(-2), ":k/v", 200))
        .unwrap();
    let seq_before = db2.commit_seq();
    assert_eq!(seq_before, 2);

    // Stage an un-synced write and simulate power loss
    bad[0] ^= 0xFF;
    db2.storage.write_page(db2.superblock.next_page, &bad).unwrap();
    db2.storage.crash_and_recover();

    let db3 = SlateDb::open(db2.storage).unwrap();
    assert_eq!(db3.commit_seq(), 2);
    db3.verify_all_checksums().unwrap();

    // Corrupt a live data/manifest page and ensure checksum mismatch is caught
    let mut sim3 = db3.storage;
    let mpage = db3.superblock.manifest_page;
    let mut page_buf = [0u8; PAGE_SIZE];
    sim3.read_page(mpage, &mut page_buf).unwrap();
    page_buf[17] ^= 0x5A;
    sim3.write_page(mpage, &page_buf).unwrap();
    sim3.sync().unwrap();
    let reopen_err = SlateDb::open(sim3).err().unwrap();
    assert!(matches!(
        reopen_err,
        SlateError::Storage(slate::StorageError::ChecksumMismatch)
    ));
}

#[test]
fn test_long_string_collation_or_join_binds_pull_wildcard_and_bit_rot() {
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(":doc/title", AttrSchema::new(ValueType::Str));
    db.define_attr(":doc/score", AttrSchema::new(ValueType::Int));
    db.define_attr(":doc/tag", AttrSchema::many(ValueType::Str));

    let pfx = "very_long_shared_prefix_"; // > 14 bytes -> identical CollationKey16!
    let rep = db
        .transact(
            TxBuilder::new()
                .assert(EntityArg::Temp(-1), ":doc/title", format!("{}beta", pfx))
                .assert(EntityArg::Temp(-1), ":doc/score", 10)
                .assert(EntityArg::Temp(-1), ":doc/tag", "a")
                .assert(EntityArg::Temp(-2), ":doc/title", format!("{}alpha", pfx))
                .assert(EntityArg::Temp(-2), ":doc/score", 20)
                .assert(EntityArg::Temp(-2), ":doc/tag", "b")
                .assert(EntityArg::Temp(-3), ":doc/title", format!("{}gamma", pfx))
                .assert(EntityArg::Temp(-3), ":doc/score", 20)
                .assert(EntityArg::Temp(-3), ":doc/tag", "c"),
        )
        .unwrap();

    // OrderBy on >14-byte strings with identical CollationKey16 must fall back to exact Arena order!
    let q_ord = Query::find_coll(FindExpr::Var(Var(1)))
        .where_pat(Term::var(0), ":doc/title", Term::var(1))
        .order_by(Var(1), OrderDir::Asc)
        .offset(1)
        .limit(1);
    let (s_ord, r_ord) = db.query(&q_ord, &[]).unwrap();
    assert_eq!(s_ord.vec_len(r_ord), Some(1));
    assert_eq!(
        read_str(&s_ord, s_ord.vec_get(r_ord, 0).unwrap()),
        format!("{}beta", pfx)
    );

    // Or + Bind::Coll + CountDistinct + Min + Max + Avg
    let q_or = Query::find_rel(vec![
        FindExpr::CountDistinct(Var(2)),
        FindExpr::Min(Var(2)),
        FindExpr::Max(Var(2)),
        FindExpr::Avg(Var(2)),
    ])
    .where_pat(Term::var(0), ":doc/tag", Term::var(1))
    .where_or(vec![
        vec![WhereClause::Pred {
            op: PredOp::Eq,
            lhs: Term::var(1),
            rhs: Term::val("a"),
        }],
        vec![WhereClause::Pred {
            op: PredOp::Eq,
            lhs: Term::var(1),
            rhs: Term::val("c"),
        }],
    ])
    .where_pat(Term::var(0), ":doc/score", Term::var(2));
    let (so, ro) = db.query(&q_or, &[]).unwrap();
    let row = so.vec_get(ro, 0).unwrap();
    assert_eq!(so.read_i64(so.vec_get(row, 0).unwrap()), Some(2));
    assert_eq!(so.read_i64(so.vec_get(row, 1).unwrap()), Some(10));
    assert_eq!(so.read_i64(so.vec_get(row, 2).unwrap()), Some(20));

    // Bind::Rel
    let q_bind = Query::find_coll(FindExpr::Var(Var(0)))
        .where_pat(Term::var(0), ":doc/tag", Term::var(1));
    let (sb, rb) = db
        .query(
            &q_bind,
            &[Bind::Coll(
                Var(1),
                vec![QueryVal::Str("a".into()), QueryVal::Str("c".into())],
            )],
        )
        .unwrap();
    assert_eq!(sb.vec_len(rb), Some(2));

    // PullMany with Wildcard sharing single Shape
    let eids = vec![rep.tempids[&-1], rep.tempids[&-2], rep.tempids[&-3]];
    let (pw, rw) = db.pull_many(&eids, &PullSpec::new().wildcard()).unwrap();
    assert_eq!(pw.vec_len(rw), Some(3));
    let doc0 = pw.vec_get(rw, 0).unwrap();
    assert_eq!(pw.record_get(doc0, b":doc/score").and_then(|r| pw.read_i64(r)), Some(10));

    // Bind::Scalar used inside a predicate (qpred2 pattern: [(> ?score ?min)])
    let q_pred_bind = Query::find_coll(FindExpr::Var(Var(0)))
        .where_pat(Term::var(0), ":doc/score", Term::var(1))
        .where_pred(PredOp::Gt, Term::var(1), Term::var(2));
    let (spb, rpb) = db
        .query(&q_pred_bind, &[Bind::Scalar(Var(2), QueryVal::Int(15))])
        .unwrap();
    assert_eq!(spb.vec_len(rpb), Some(2)); // scores 20 and 30

    // Bit-rot injection on WAL frame + EAV data block caught by verify_all_checksums()
    let mut sim_db = SlateDb::open(FaultySimStorage::new(99)).unwrap();
    sim_db.define_attr(":x/v", AttrSchema::new(ValueType::Int));
    sim_db
        .transact(TxBuilder::new().assert(EntityArg::Temp(-1), ":x/v", 42))
        .unwrap();
    sim_db.verify_all_checksums().unwrap();
    // Corrupt WAL page, verify caught, then restore and checkpoint to test EAV L0 block bit-rot
    let mut saved_wal = [0u8; PAGE_SIZE];
    sim_db.storage.read_page(slate::storage::WAL_START_PAGE, &mut saved_wal).unwrap();
    assert!(sim_db.storage.inject_bit_rot(slate::storage::WAL_START_PAGE, 110));
    assert!(matches!(
        sim_db.verify_all_checksums(),
        Err(SlateError::Storage(slate::StorageError::ChecksumMismatch))
    ));
    sim_db.storage.write_page(slate::storage::WAL_START_PAGE, &saved_wal).unwrap();
    sim_db.storage.sync().unwrap();
    sim_db.flush_and_commit().unwrap();
    let eav_page = sim_db.manifest.eav.l0[0][0].page_id;
    assert!(sim_db.storage.inject_bit_rot(eav_page, 128));
    sim_db.cache.clear();
    assert!(matches!(
        sim_db.verify_all_checksums(),
        Err(SlateError::Storage(slate::StorageError::ChecksumMismatch))
    ));
}

#[test]
fn test_wal_crash_recovery_checkpoint_recycling_and_tx_rollback() {
    // 1. Transaction error rollback leaves zero orphan state in arena / next_eid
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(
        ":u/id",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
    );
    db.define_attr(":u/name", AttrSchema::new(ValueType::Str));
    db.transact(
        TxBuilder::new()
            .assert(EntityArg::Temp(-1), ":u/id", "unique_key_long_string_12345")
            .assert(EntityArg::Temp(-1), ":u/name", "Alice"),
    )
    .unwrap();
    let eid_before = db.superblock.next_eid;
    let arena_before = db.store.arena.words.len();
    let err = db.transact(
        TxBuilder::new()
            .assert(EntityArg::Temp(-1), ":u/name", "LongOrphanStringShouldRollback_0123456789")
            .assert(EntityArg::Temp(-1), ":u/id", "shared_conflict_key_long_0123456789")
            .assert(EntityArg::Temp(-2), ":u/id", "shared_conflict_key_long_0123456789"),
    );
    assert!(matches!(err, Err(SlateError::UniqueConflict { .. })));
    assert_eq!(db.superblock.next_eid, eid_before);
    assert_eq!(db.store.arena.words.len(), arena_before);

    // 2. Torn WAL frame on crash rolls back cleanly while keeping prior WAL commits
    let mut sim = FaultySimStorage::new(777);
    {
        let mut sdb = SlateDb::open(sim).unwrap();
        sdb.define_attr(
            ":p/id",
            AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
        );
        sdb.define_attr(":p/val", AttrSchema::new(ValueType::Int));
        for i in 0..5u64 {
            sdb.transact(
                TxBuilder::new()
                    .assert(EntityArg::Temp(-1), ":p/id", format!("person-uuid-{:016}", i))
                    .assert(EntityArg::Temp(-1), ":p/val", i as i64),
            )
            .unwrap();
        }
        // Write a torn unsynced WAL frame at wal_cursor and crash!
        let mut bad_wal = [0u8; PAGE_SIZE];
        bad_wal[0..4].copy_from_slice(&slate::storage::WAL_MAGIC.to_le_bytes());
        sdb.storage
            .write_page(slate::storage::WAL_START_PAGE + sdb.wal_cursor, &bad_wal)
            .unwrap();
        sdb.storage.crash_and_recover();
        sim = sdb.storage;
    }
    let mut sdb2 = SlateDb::open(sim).unwrap();
    assert_eq!(sdb2.commit_seq(), 5);
    sdb2.verify_all_checksums().unwrap();

    // 3. Multiple checkpoints + two-generation free-page recycling keep next_page bounded
    for batch_idx in 0..6u64 {
        for j in 0..260u64 {
            let k = (batch_idx * 10 + (j % 50)) as u64;
            sdb2.transact(
                TxBuilder::new()
                    .assert(EntityArg::Temp(-1), ":p/id", format!("person-uuid-{:016}", k))
                    .assert(EntityArg::Temp(-1), ":p/val", (batch_idx * 1000 + j) as i64),
            )
            .unwrap();
        }
    }
    sdb2.flush_and_commit().unwrap();
    sdb2.verify_all_checksums().unwrap();
    assert!(
        !sdb2.manifest.free_extents.is_empty() || !sdb2.manifest.quarantine_extents.is_empty(),
        "expected free-page tracking to be populated across checkpoints"
    );
    let total_pages_used = sdb2.superblock.next_page;
    assert!(
        total_pages_used < 600,
        "expected bounded page growth via WAL + free-page recycling, got next_page={}",
        total_pages_used
    );
}

#[test]
fn test_group_commit_concurrent_writers_bg_ckpt_and_reopen() {
    use slate::GroupCommitDb;
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    use std::thread;

    let path = std::env::temp_dir().join("slate_group_commit_test.db");
    let _ = std::fs::remove_file(&path);

    let storage = FileStorage::open(&path).unwrap();
    let mut sdb = SlateDb::open(storage).unwrap();
    sdb.define_attr(
        ":item/key",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Value),
    );
    sdb.define_attr(":item/val", AttrSchema::new(ValueType::Int));
    sdb.flush_and_commit().unwrap();

    let gc = Arc::new(GroupCommitDb::new(sdb));
    let done = Arc::new(AtomicBool::new(false));

    // Concurrent reader thread polling while writers & background checkpoint run
    let gc_reader = Arc::clone(&gc);
    let done_reader = Arc::clone(&done);
    let reader = thread::spawn(move || {
        let q = Query::find_rel(vec![FindExpr::Count(Var(0))])
            .where_pat(Term::var(0), ":item/key", Term::var(1));
        let mut prev_count = 0i64;
        while !done_reader.load(Ordering::Acquire) {
            let (store, res) = gc_reader.query(&q, &[]).unwrap();
            let v = store.vec_get(res, 0).and_then(|r| store.vec_get(r, 0));
            if let Some(vr) = v {
                if let Some(c) = store.read_i64(vr) {
                    assert!(c >= prev_count, "monotonic count violation: {} < {}", c, prev_count);
                    prev_count = c;
                }
            }
            thread::yield_now();
        }
    });

    // 16 concurrent writer threads; thread 0 also intentionally triggers unique conflict once
    let mut handles = Vec::new();
    for tid in 0..16u64 {
        let gc_w = Arc::clone(&gc);
        handles.push(thread::spawn(move || {
            let mut ok_count = 0usize;
            for j in 0..80u64 {
                let key = format!("k-{:02}-{:04}", tid, j);
                let tx = TxBuilder::new()
                    .assert(EntityArg::Temp(-1), ":item/key", key.clone())
                    .assert(EntityArg::Temp(-1), ":item/val", (tid * 1000 + j) as i64);
                gc_w.transact(tx).unwrap();
                ok_count += 1;

                // Intentionally collide on unique key every 20 txs to verify per-tx rollback inside group
                if j % 20 == 19 {
                    let dup = TxBuilder::new()
                        .assert(EntityArg::Temp(-1), ":item/key", key)
                        .assert(EntityArg::Temp(-1), ":item/val", -999i64);
                    let err = gc_w.transact(dup).unwrap_err();
                    assert!(matches!(err, slate::SlateError::UniqueConflict { .. }));
                }
            }
            ok_count
        }));
    }

    let mut total_ok = 0usize;
    for h in handles {
        total_ok += h.join().unwrap();
    }
    assert_eq!(total_ok, 16 * 80);

    done.store(true, Ordering::Release);
    reader.join().unwrap();

    // Verify all 1,280 records are visible before and after reopen
    let q_count = Query::find_rel(vec![FindExpr::Count(Var(0))])
        .where_pat(Term::var(0), ":item/key", Term::var(1));
    let (s1, r1) = gc.query(&q_count, &[]).unwrap();
    let cnt1 = s1.read_i64(s1.vec_get(s1.vec_get(r1, 0).unwrap(), 0).unwrap()).unwrap();
    assert_eq!(cnt1, 1280);

    gc.verify_all_checksums().unwrap();
    drop(gc);

    let storage2 = FileStorage::open(&path).unwrap();
    let db2 = SlateDb::open(storage2).unwrap();
    db2.verify_all_checksums().unwrap();
    let (s2, r2) = db2.query(&q_count, &[]).unwrap();
    let cnt2 = s2.read_i64(s2.vec_get(s2.vec_get(r2, 0).unwrap(), 0).unwrap()).unwrap();
    assert_eq!(cnt2, 1280);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_bloom_64kb_extents_and_adaptive_ave_telemetry() {
    use slate::tx::{AttrHandle, TypedTxBatch};

    let path = std::env::temp_dir().join("slate_bloom_extents_test.db");
    let _ = std::fs::remove_file(&path);

    let storage = FileStorage::open(&path).unwrap();
    let mut db = SlateDb::open(storage).unwrap();
    db.define_attr(":doc/id", AttrSchema::new(ValueType::Int).unique(UniqueMode::Value));
    db.define_attr(":doc/payload", AttrSchema::new(ValueType::Str));

    let h_id: AttrHandle = db.attr_handle(":doc/id").unwrap();
    let h_payload: AttrHandle = db.attr_handle(":doc/payload").unwrap();

    // Flush across 5 batches (> L0_COMPACT_TRIGGER) so L1/L2 64KB extents & BlockBlooms are built!
    for round in 0..5u64 {
        let mut tb = TypedTxBatch::new_fresh(1200, 12000);
        for i in 0..600u64 {
            let seq = round * 600 + i + 1;
            let eid = db.alloc_eid();
            tb.assert_i64(eid, h_id, seq as i64);
            tb.assert_str(eid, h_payload, &format!("payload-{}", seq));
        }
        db.transact_typed(&tb).unwrap();
        db.flush_and_commit().unwrap();
    }

    assert!(!db.manifest.eav.l1.is_empty() || !db.manifest.eav.l2.is_empty());
    for m in db.manifest.eav.l1.iter().chain(db.manifest.eav.l2.iter()) {
        assert!(m.bloom.is_some());
    }
    for m in db.manifest.ave.l1.iter().chain(db.manifest.ave.l2.iter()) {
        if m.min_a <= h_id.0 && h_id.0 <= m.max_a {
            assert!(m.bloom.is_some(), "unique/point-queried attr should have Ave BlockBloom");
        } else {
            assert!(m.bloom.is_none(), "unread non-unique attr should skip Ave BlockBloom in Stage 2");
        }
    }

    // Verify point lookup hits and non-existent lookup misses (exercising Bloom filter skips)
    let q_hit = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(1), ":doc/id", Term::val(1500i64))
        .where_pat(Term::var(1), ":doc/payload", Term::var(0));
    let (sh, rh) = db.query(&q_hit, &[]).unwrap();
    assert_eq!(read_str(&sh, rh), "payload-1500");

    let q_miss = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(1), ":doc/id", Term::val(999999i64))
        .where_pat(Term::var(1), ":doc/payload", Term::var(0));
    let (_, rm) = db.query(&q_miss, &[]).unwrap();
    assert!(rm.val == strata::val64::val_nil());

    // Telemetry & adaptive AVE demotion/rebuild
    let (reads_id, writes_id, _) = db.attr_telemetry(":doc/id").unwrap();
    assert!(writes_id >= 3000);
    assert!(reads_id >= 2);
    let (_, writes_pay, _) = db.attr_telemetry(":doc/payload").unwrap();
    assert_eq!(writes_pay, 3000);

    // Demote write-heavy zero-AVE-read `:doc/payload` to noindex
    let demoted = db.auto_tune_ave(1000);
    assert_eq!(demoted, vec![h_payload.0]);
    assert!(db.schema.get(h_payload.0).noindex);

    // Rebuild AVE from EAV when later queried by value
    let rebuilt = db.rebuild_ave_for_attr(":doc/payload").unwrap();
    assert_eq!(rebuilt, 3000);
    assert!(!db.schema.get(h_payload.0).noindex);

    let q_by_payload = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(1), ":doc/payload", Term::val("payload-2500"))
        .where_pat(Term::var(1), ":doc/id", Term::var(0));
    let (sp, rp) = db.query(&q_by_payload, &[]).unwrap();
    assert_eq!(sp.read_i64(rp).unwrap(), 2500);

    db.flush_and_commit().unwrap();
    drop(db);

    // Reopen and verify Bloom metadata + rebuilt AVE survived Manifest serialization
    let storage2 = FileStorage::open(&path).unwrap();
    let db2 = SlateDb::open(storage2).unwrap();
    db2.verify_all_checksums().unwrap();
    for m in db2.manifest.eav.l1.iter().chain(db2.manifest.eav.l2.iter()) {
        assert!(m.bloom.is_some());
    }
    let (sp2, rp2) = db2.query(&q_by_payload, &[]).unwrap();
    assert_eq!(sp2.read_i64(rp2).unwrap(), 2500);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_columnar_codecs_zone_maps_and_wide_groups() {
    // 1. Direct codec round-trips & compression ratios
    assert_eq!(zigzag_decode(zigzag_encode(0)), 0);
    assert_eq!(zigzag_decode(zigzag_encode(-1)), -1);
    assert_eq!(zigzag_decode(zigzag_encode(i64::MIN)), i64::MIN);
    assert_eq!(zigzag_decode(zigzag_encode(i64::MAX)), i64::MAX);

    let monotonic_ts: Vec<u64> = (0..10_000u64).map(|i| 1_700_000_000_000 + i * 1000).collect();
    let dod = encode_dod_u64(&monotonic_ts);
    assert_eq!(dod[0], CODEC_DELTA_DOD);
    assert!(dod.len() < monotonic_ts.len() * 8 / 6, "DoD len={}", dod.len());
    assert_eq!(decode_column_u64(&dod).unwrap(), monotonic_ts);

    let narrow_ints: Vec<u64> = (0..10_000u64).map(|i| 500 + (i % 64)).collect();
    let for_b = encode_for_u64(&narrow_ints);
    assert_eq!(for_b[0], CODEC_FOR_BITPACK);
    assert!(for_b.len() < narrow_ints.len() * 8 / 8, "FOR len={}", for_b.len());
    assert_eq!(decode_column_u64(&for_b).unwrap(), narrow_ints);

    let f64_series: Vec<u64> = (0..2_000usize)
        .map(|i| {
            let v = if i % 4 == 0 { 42.5 + (i as f64) * 0.001 } else { 42.5 };
            v.to_bits()
        })
        .collect();
    let gor = encode_gorilla_u64(&f64_series);
    assert_eq!(gor[0], CODEC_GORILLA_XOR);
    assert!(gor.len() < f64_series.len() * 8 / 2, "Gorilla len={}", gor.len());
    assert_eq!(decode_column_u64(&gor).unwrap(), f64_series);

    let low_card: Vec<u64> = (0..10_000u64).map(|i| (i / 100) % 4).collect();
    let drle = encode_dict_rle_u64(&low_card).unwrap();
    assert_eq!(drle[0], CODEC_DICT_RLE);
    assert!(drle.len() < 1000, "Dict+RLE len={}", drle.len());
    assert_eq!(decode_column_u64(&drle).unwrap(), low_card);

    let raw = encode_raw_u64(&[0, 1, u64::MAX, i64::MIN as u64]);
    assert_eq!(decode_column_u64(&raw).unwrap(), vec![0, 1, u64::MAX, i64::MIN as u64]);
    assert_eq!(decode_column_u64(&encode_best_u64(&monotonic_ts)).unwrap(), monotonic_ts);

    // 2. Database columnar compression, Value Zone Maps, & Wide Groups + FileStorage persistence
    use slate::tx::TypedTxBatch;
    let path = std::env::temp_dir().join("slate_test_m4_columnar.db");
    let _ = std::fs::remove_file(&path);
    let storage = FileStorage::open(&path).unwrap();
    let mut db = SlateDb::open(storage).unwrap();

    db.define_attr(":m/ts", AttrSchema::new(ValueType::Int)).unwrap();
    db.define_attr(":m/val", AttrSchema::new(ValueType::Int)).unwrap();
    db.define_attr(":m/tag", AttrSchema::new(ValueType::Str)).unwrap();
    let h_ts = db.attr_handle(":m/ts").unwrap();
    let h_val = db.attr_handle(":m/val").unwrap();
    let h_tag = db.attr_handle(":m/tag").unwrap();

    for chunk_start in (0..2500u64).step_by(500) {
        let mut batch = TypedTxBatch::new_fresh(1500, 8192);
        for i in chunk_start..chunk_start + 500 {
            let eid = db.alloc_eid();
            batch.assert_i64(eid, h_ts, 10_000 + (i as i64) * 10);
            batch.assert_i64(eid, h_val, (i as i64) * 2);
            batch.assert_str(eid, h_tag, if i % 2 == 0 { "prod" } else { "staging" });
        }
        db.transact_typed(&batch).unwrap();
    }

    let wg_id = db.define_wide_group("metrics", &[":m/ts", ":m/val", ":m/tag"]).unwrap();
    assert_eq!(wg_id, 0);
    let n_segs = db.compact_columnar().unwrap();
    assert!(n_segs >= 3);
    let n_wide = db.compact_wide_groups().unwrap();
    assert_eq!(n_wide, 1);

    let (segs, rows, comp_b, raw_b) = db.columnar_stats(":m/ts");
    assert_eq!(segs, 1);
    assert_eq!(rows, 2500);
    assert!(comp_b * 3 < raw_b, "comp={} raw={}", comp_b, raw_b);

    let (hits, scanned, _pruned) = db.scan_attr_columnar_i64(":m/val", 4900, 4998).unwrap();
    assert_eq!(scanned, 1);
    assert_eq!(hits.len(), 50);
    assert_eq!(hits[0].1, 4900);
    assert_eq!(hits[49].1, 4998);

    // Out-of-bounds range should be pruned 100% by Value Zone Maps!
    let (empty_hits, scanned2, pruned2) = db.scan_attr_columnar_i64(":m/val", 99_999, 100_000).unwrap();
    assert!(empty_hits.is_empty());
    assert_eq!(scanned2, 0);
    assert_eq!(pruned2, 1);

    let wide_rows = db.scan_wide_group("metrics").unwrap();
    assert_eq!(wide_rows.len(), 2500);

    db.verify_all_checksums().unwrap();
    drop(db);

    // Reopen and verify columnar + wide chunks survive Manifest persistence
    let storage2 = FileStorage::open(&path).unwrap();
    let db2 = SlateDb::open(storage2).unwrap();
    db2.verify_all_checksums().unwrap();
    let (hits2, _, _) = db2.scan_attr_columnar_i64(":m/val", 4900, 4998).unwrap();
    assert_eq!(hits2.len(), 50);
    assert_eq!(db2.scan_wide_group("metrics").unwrap().len(), 2500);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_roaring_bitmap_index_and_time_series_drop_older_than() {
    // 1. RoaringBitmap array -> bitmap promotion, intersect, remove
    let mut r1 = RoaringBitmap::new();
    let mut r2 = RoaringBitmap::new();
    for i in 0..5000u32 {
        r1.insert(i * 2);
        if i < 2000 {
            r2.insert(i * 4);
        }
    }
    assert!(r1.contains(8000));
    assert!(!r1.contains(8001));
    assert_eq!(r1.cardinality(), 5000);
    let r_and = r1.intersect(&r2);
    assert_eq!(r_and.cardinality(), 2000);
    assert!(r1.remove(8000));
    assert!(!r1.contains(8000));
    assert_eq!(r1.cardinality(), 4999);

    // 2. End-to-end Roaring query execution + live updates + Time-Series drop_older_than
    use slate::tx::{TxBuilder, TypedTxBatch};
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(":u/name", AttrSchema::new(ValueType::Str)).unwrap();
    db.define_attr(":u/sex", AttrSchema::new(ValueType::Str)).unwrap();
    db.define_attr(":u/ts", AttrSchema::new(ValueType::Int)).unwrap();
    let h_name = db.attr_handle(":u/name").unwrap();
    let h_sex = db.attr_handle(":u/sex").unwrap();
    let h_ts = db.attr_handle(":u/ts").unwrap();
    db.enable_time_partitioning(":u/ts", 1000).unwrap();

    let mut batch = TypedTxBatch::new_fresh(3000, 16384);
    for i in 0..1000u64 {
        let eid = db.alloc_eid();
        batch.assert_str(eid, h_name, if i % 4 == 0 { "Ivan" } else { "Petr" });
        batch.assert_str(eid, h_sex, if i % 2 == 0 { "male" } else { "female" });
        batch.assert_i64(eid, h_ts, (i as i64) * 5); // ts: 0..4995 across epochs 0..4
    }
    db.transact_typed(&batch).unwrap();
    db.compact_columnar().unwrap();

    // Baseline query without Roaring
    let q_ivan_male = Query::find_rel(vec![FindExpr::Var(Var(0))])
        .where_pat(Term::var(0), ":u/name", Term::val("Ivan"))
        .where_pat(Term::var(0), ":u/sex", Term::val("male"));
    let (s0, r0) = db.query(&q_ivan_male, &[]).unwrap();
    let base_cnt = s0.vec_len(r0).unwrap();
    assert_eq!(base_cnt, 250);

    // Enable auto-tuned Roaring index for low-cardinality `:u/sex`
    let enabled = db.auto_tune_roaring(16, 100).unwrap();
    assert!(enabled.contains(&h_sex.0));
    let (s1, r1) = db.query(&q_ivan_male, &[]).unwrap();
    assert_eq!(s1.vec_len(r1).unwrap(), 250);

    // Live overwrite & retract keep Roaring 100% consistent!
    let eid_flip = 2u64; // i=1 was ("Petr", "female", ts=5)
    db.transact(
        TxBuilder::new()
            .assert(EntityArg::Id(eid_flip), ":u/name", "Ivan")
            .assert(EntityArg::Id(eid_flip), ":u/sex", "female"),
    ).unwrap();
    // Flip eid 2 from female -> male (now matches!)
    db.transact(TxBuilder::new().assert(EntityArg::Id(eid_flip), ":u/sex", "male")).unwrap();
    let (s2, r2) = db.query(&q_ivan_male, &[]).unwrap();
    assert_eq!(s2.vec_len(r2).unwrap(), 251);

    // Drop epochs older than ts=2000 (epochs 0 and 1: ts 0..1995 => 400 entities)
    let dropped = db.drop_older_than(2000).unwrap();
    assert_eq!(dropped, 400);
    db.verify_all_checksums().unwrap();

    let (s3, r3) = db.query(&q_ivan_male, &[]).unwrap();
    // Entities 1..=400 (100 original Ivan+male + eid 2) are all dropped => 251 - 101 = 150!
    assert_eq!(s3.vec_len(r3).unwrap(), 150);
}

#[test]
fn test_sketches_wcoj_triangles_and_morsel_parallelism() {
    use slate::collation::encode_i64_key16;
    use slate::tx::TypedTxBatch;

    let tmp_dir = std::env::temp_dir().join(format!("slate_m5_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let db_path = tmp_dir.join("db.slate");

    // 1. HLL + EquiDepthHist persistence + Morsel-parallel 2500-entity join
    {
        let mut db = SlateDb::open(FileStorage::open(&db_path).unwrap()).unwrap();
        db.define_attr(":g/tag", AttrSchema::new(ValueType::Str)).unwrap();
        db.define_attr(":g/score", AttrSchema::new(ValueType::Int)).unwrap();
        let mut follows = AttrSchema::new(ValueType::Ref);
        follows.cardinality = Cardinality::Many;
        db.define_attr(":g/follows", follows).unwrap();

        let h_tag = db.attr_handle(":g/tag").unwrap();
        let h_score = db.attr_handle(":g/score").unwrap();
        let h_fol = db.attr_handle(":g/follows").unwrap();

        let mut batch = TypedTxBatch::new_fresh(10_000, 128 * 1024);
        let n_nodes = 2500u64;
        for i in 1..=n_nodes {
            let eid = db.alloc_eid();
            assert_eq!(eid, i);
            batch.assert_str(eid, h_tag, if i % 5 == 0 { "hub" } else { "leaf" });
            batch.assert_i64(eid, h_score, (i as i64) * 10);
        }
        // Build 10 disjoint triangles (e.g. nodes 1->2->3 & 1->3) + long paths across 2500 nodes
        for t in 0..10u64 {
            let a = 1 + t * 3;
            let b = a + 1;
            let c = a + 2;
            batch.assert_ref(a, h_fol, b);
            batch.assert_ref(b, h_fol, c);
            batch.assert_ref(a, h_fol, c);
        }
        // Extra non-triangle edges to test WCOJ pruning + morsel parallelism
        for i in 100..=2400u64 {
            batch.assert_ref(i, h_fol, i + 1);
        }
        db.transact_typed(&batch).unwrap();

        let sk_cnt = db.build_sketches().unwrap();
        assert_eq!(sk_cnt, 3);
        let sk_score = db.attr_sketch(":g/score").unwrap();
        assert_eq!(sk_score.total_rows, 2500);
        let ndv_score = sk_score.hll_v.estimate_ndv();
        assert!(ndv_score >= 1600 && ndv_score <= 3600, "unexpected HLL NDV: {ndv_score}");
        let lo_k = encode_i64_key16(5000);
        let hi_k = encode_i64_key16(15000);
        let est_rng = sk_score.estimate_range_v(&lo_k.bytes, &hi_k.bytes);
        assert!(est_rng >= 700 && est_rng <= 1400, "unexpected hist est: {est_rng}");

        // Triangle query (triggers WCOJ Leapfrog Triejoin!)
        let q_tri = Query::find_rel(vec![
            FindExpr::Var(Var(0)),
            FindExpr::Var(Var(1)),
            FindExpr::Var(Var(2)),
        ])
        .where_pat(Term::var(0), ":g/follows", Term::var(1))
        .where_pat(Term::var(1), ":g/follows", Term::var(2))
        .where_pat(Term::var(0), ":g/follows", Term::var(2));
        let (st, rt) = db.query(&q_tri, &[]).unwrap();
        assert_eq!(st.vec_len(rt).unwrap(), 10);

        // Morsel-parallel 2-hop join across > 2048 rows
        let q_morsel = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
            .where_pat(Term::var(0), ":g/score", Term::var(2))
            .where_pat(Term::var(0), ":g/tag", Term::var(1));
        let (sm, rm) = db.query(&q_morsel, &[]).unwrap();
        assert_eq!(sm.vec_len(rm).unwrap(), 2500);
    }

    // 2. Reopen file and confirm persisted SLSKH1 sketches + WCOJ still match
    {
        let db2 = SlateDb::open(FileStorage::open(&db_path).unwrap()).unwrap();
        db2.verify_all_checksums().unwrap();
        let sk_score = db2.attr_sketch(":g/score").unwrap();
        assert_eq!(sk_score.total_rows, 2500);
        let q_tri = Query::find_rel(vec![
            FindExpr::Var(Var(0)),
            FindExpr::Var(Var(1)),
            FindExpr::Var(Var(2)),
        ])
        .where_pat(Term::var(0), ":g/follows", Term::var(1))
        .where_pat(Term::var(1), ":g/follows", Term::var(2))
        .where_pat(Term::var(0), ":g/follows", Term::var(2));
        let (st, rt) = db2.query(&q_tri, &[]).unwrap();
        assert_eq!(st.vec_len(rt).unwrap(), 10);
    }
    let _ = std::fs::remove_dir_all(&tmp_dir);
}


