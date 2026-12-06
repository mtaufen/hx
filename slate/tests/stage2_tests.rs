use std::sync::Arc;
use slate::query_ast::{FindExpr, PredOp, Query, QueryVal, Term, Var};
use slate::schema::{AttrSchema, ValueType};
use slate::storage::FileStorage;
use slate::tx::TypedTxBatch;
use slate::{EntityArg, GroupCommitDb, SlateDb, TxBuilder};

fn read_str(store: &strata::strata::StrataStore, r: strata::strata::StrataRef) -> String {
    let bytes = store.read_bytes(r).unwrap();
    String::from_utf8(bytes).unwrap()
}

#[test]
fn test_stage2_self_driving_adaptive_ave_demotion_lazy_rebuild_and_selective_bloom() {
    let dir = std::env::temp_dir().join(format!("slate_s2_ave_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("ave.slate");

    let mut db = SlateDb::open(FileStorage::open(&path).unwrap()).unwrap();
    db.define_attr(":item/id", AttrSchema::new(ValueType::Int));
    db.define_attr(":item/payload", AttrSchema::new(ValueType::Str));
    db.define_attr(":item/range_only", AttrSchema::new(ValueType::Int));
    let h_id = db.attr_handle(":item/id").unwrap();
    let h_pay = db.attr_handle(":item/payload").unwrap();
    let h_rng = db.attr_handle(":item/range_only").unwrap();

    // Ingest 4,500 rows (>= 4096 auto-demote threshold) across 2 batches
    for b in 0..2u64 {
        let mut batch = TypedTxBatch::new_fresh(7000, 32_768);
        for i in 0..2250u64 {
            let idx = b * 2250 + i;
            let eid = db.alloc_eid();
            batch.assert_i64(eid, h_id, idx as i64);
            batch.assert_str(eid, h_pay, &format!("raw-payload-{:05}", idx));
            batch.assert_i64(eid, h_rng, (idx % 100) as i64);
        }
        db.transact_typed(&batch).unwrap();
    }

    // Point-query `:item/id` and range-query `:item/range_only`, leave `:item/payload` unread
    let q_id = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(1), ":item/id", Term::val(100i64))
        .where_pat(Term::var(1), ":item/payload", Term::var(0));
    let (s0, r0) = db.query(&q_id, &[]).unwrap();
    assert_eq!(read_str(&s0, r0), "raw-payload-00100");

    let q_rng = Query::find_rel(vec![FindExpr::Var(Var(0))])
        .where_pat(Term::var(0), ":item/range_only", Term::var(1))
        .where_pred(PredOp::Ge, Term::var(1), Term::val(95i64));
    let (sr, rr) = db.query(&q_rng, &[]).unwrap();
    assert_eq!(sr.vec_len(rr).unwrap(), 45 * 5);

    // Flush triggers Stage 2 self-driving AVE demotion on `:item/payload`
    db.flush_and_commit().unwrap();
    assert!(!db.schema.get(h_id.0).noindex);
    assert!(db.schema.get(h_pay.0).noindex, "payload should auto-demote to noindex");
    assert!(db.manifest.auto_demoted_ave.contains(&h_pay.0));

    // Write additional rows while `:item/payload` is demoted (skips AVE writes)
    let mut batch2 = TypedTxBatch::new_fresh(1000, 8192);
    for idx in 4500..4600u64 {
        let eid = db.alloc_eid();
        batch2.assert_i64(eid, h_id, idx as i64);
        batch2.assert_str(eid, h_pay, &format!("raw-payload-{:05}", idx));
        batch2.assert_i64(eid, h_rng, 50);
    }
    db.transact_typed(&batch2).unwrap();

    // Query `:item/payload` by value even while demoted: EAV fallback returns exact result!
    let q_pay = Query::find_scalar(FindExpr::Var(Var(0)))
        .where_pat(Term::var(1), ":item/payload", Term::val("raw-payload-04550"))
        .where_pat(Term::var(1), ":item/id", Term::var(0));
    let prep_while_demoted = db.prepare(&q_pay);
    let (sp0, rp0) = prep_while_demoted.execute(&db, &[], &mut Default::default()).unwrap();
    assert_eq!(sp0.read_i64(rp0).unwrap(), 4550);

    // Next transaction/checkpoint automatically rebuilds AVE for `:item/payload`!
    db.transact(TxBuilder::new().assert(EntityArg::Id(4600), ":item/id", 4600i64)).unwrap();
    assert!(!db.schema.get(h_pay.0).noindex, "payload AVE should auto-rebuild on read");
    assert!(!db.manifest.auto_demoted_ave.contains(&h_pay.0));

    // Query again (now using rebuilt AVE!)
    let (sp1, rp1) = db.query(&q_pay, &[]).unwrap();
    assert_eq!(sp1.read_i64(rp1).unwrap(), 4550);

    // Selective Bloom check: range-only attribute has 0 Ave point reads, `:item/id` has point reads
    assert!(db.telemetry.ave_point_reads(h_id.0) > 0);
    assert_eq!(db.telemetry.ave_point_reads(h_rng.0), 0);

    // Flush 3 more small batches (total 4 L0 blocks) to trigger L0->L1 Ave compaction with selective Bloom
    for k in 0..3u64 {
        db.transact(TxBuilder::new().assert(EntityArg::Id(4601 + k), ":item/id", (4601 + k) as i64))
            .unwrap();
        db.flush_and_commit().unwrap();
    }
    assert!(!db.manifest.ave.l1.is_empty() || !db.manifest.ave.l2.is_empty());
    let has_bloom_for_id = db
        .manifest
        .ave
        .l1
        .iter()
        .chain(db.manifest.ave.l2.iter())
        .any(|m| m.min_a <= h_id.0 && h_id.0 <= m.max_a && m.bloom.is_some());
    assert!(has_bloom_for_id, "point-queried attr should have Ave BlockBloom");
    for m in db.manifest.ave.l1.iter().chain(db.manifest.ave.l2.iter()) {
        if m.min_a >= h_rng.0 && m.max_a <= h_rng.0 {
            assert!(m.bloom.is_none(), "range-only attr should skip Ave BlockBloom");
        }
    }
    drop(db);

    let db2 = SlateDb::open(FileStorage::open(&path).unwrap()).unwrap();
    db2.verify_all_checksums().unwrap();
    let gc = Arc::new(GroupCommitDb::new(db2));
    let (sp2, rp2) = gc.query(&q_pay, &[]).unwrap();
    assert_eq!(sp2.read_i64(rp2).unwrap(), 4550);
    gc.with_db(|inner| {
        assert!(!inner.schema.get(h_pay.0).noindex);
    })
    .unwrap();

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn test_stage2_self_driving_columnar_wide_roaring_sketches_and_linearizable_mutation() {
    let dir = std::env::temp_dir().join(format!("slate_s2_auto_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("auto.slate");

    {
        let mut db = SlateDb::open(FileStorage::open(&path).unwrap()).unwrap();
        db.define_attr(":ev/ts", AttrSchema::new(ValueType::Int));
        db.define_attr(":ev/val", AttrSchema::new(ValueType::Int));
        db.define_attr(":ev/region", AttrSchema::new(ValueType::Str));
        db.define_attr(":ev/plan", AttrSchema::new(ValueType::Str));
        let h_ts = db.attr_handle(":ev/ts").unwrap();
        let h_val = db.attr_handle(":ev/val").unwrap();
        let h_reg = db.attr_handle(":ev/region").unwrap();
        let h_plan = db.attr_handle(":ev/plan").unwrap();

        // Ingest 2,000 homogeneous entities (8,000 datoms >= 1,024 threshold)
        // WITHOUT calling define_wide_group, compact_columnar, auto_tune_roaring, or build_sketches!
        let mut batch = TypedTxBatch::new_fresh(8000, 16_384);
        for i in 0..2000u64 {
            let eid = db.alloc_eid();
            batch.assert_i64(eid, h_ts, (i as i64) * 10);
            batch.assert_i64(eid, h_val, (i % 100) as i64);
            batch.assert_str(eid, h_reg, if i % 4 == 0 { "US" } else { "EU" });
            batch.assert_str(eid, h_plan, if i % 5 == 0 { "pro" } else { "free" });
        }
        db.transact_typed(&batch).unwrap();
        db.flush_and_commit().unwrap();

        // Verify Stage 2 self-driving built everything automatically!
        assert!(db.is_columnar_fresh());
        assert_eq!(db.manifest.sketches.len(), 4);
        assert!(db.manifest.columnar_segments.len() >= 4);
        assert!(db.roaring.attrs.contains_key(&h_reg.0));
        assert!(db.roaring.attrs.contains_key(&h_plan.0));
        assert!(!db.manifest.wide_groups.is_empty());
        assert!(!db.manifest.wide_chunks.is_empty());

        // Analytical range query -> automatically served by columnar zone-map pushdown
        let q_ts = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
            .where_pat(Term::var(0), ":ev/ts", Term::var(1))
            .where_pred(PredOp::Ge, Term::var(1), Term::val(19_500i64));
        let (st, rt) = db.query(&q_ts, &[]).unwrap();
        assert_eq!(st.vec_len(rt).unwrap(), 50);

        // Multi-attribute scan -> automatically served by WideChunk co-located scan
        let q_wide = Query::find_rel(vec![
            FindExpr::Var(Var(0)),
            FindExpr::Var(Var(1)),
            FindExpr::Var(Var(2)),
        ])
        .where_pat(Term::var(0), ":ev/ts", Term::var(1))
        .where_pat(Term::var(0), ":ev/val", Term::var(2))
        .where_pat(Term::var(0), ":ev/region", Term::Const(QueryVal::Str("US".into())))
        .where_pat(Term::var(0), ":ev/plan", Term::Const(QueryVal::Str("pro".into())));
        let (sw, rw) = db.query(&q_wide, &[]).unwrap();
        assert_eq!(sw.vec_len(rw).unwrap(), 100); // i % 20 == 0 => 2000/20 = 100

        // Live mutation invalidates `is_columnar_fresh()` immediately for linearizability
        db.transact(
            TxBuilder::new()
                .assert(EntityArg::Id(2), ":ev/region", "US")
                .assert(EntityArg::Id(2), ":ev/plan", "pro"),
        )
        .unwrap();
        assert!(!db.is_columnar_fresh());
        let (sw2, rw2) = db.query(&q_wide, &[]).unwrap();
        assert_eq!(sw2.vec_len(rw2).unwrap(), 101);

        // 3 more flushes (total 4 L0 blocks) trigger L0->L1 compaction which refreshes columnar & wide chunks automatically!
        for k in 0..3u64 {
            db.transact(TxBuilder::new().assert(EntityArg::Id(10_000 + k), ":ev/val", 999i64))
                .unwrap();
            db.flush_and_commit().unwrap();
        }
        assert!(db.is_columnar_fresh());
        let (sw3, rw3) = db.query(&q_wide, &[]).unwrap();
        assert_eq!(sw3.vec_len(rw3).unwrap(), 101);
    }

    // Reopen from disk preserves fresh columnar + wide + sketches + auto-demoted state
    {
        let db2 = SlateDb::open(FileStorage::open(&path).unwrap()).unwrap();
        db2.verify_all_checksums().unwrap();
        assert!(db2.is_columnar_fresh());
        assert_eq!(db2.manifest.sketches.len(), 4);
    }

    // Also verify heterogeneous/sparse entities (<90% common schema) do NOT create spurious wide group
    {
        let mut db_sparse = SlateDb::open_in_memory().unwrap();
        db_sparse.define_attr(":s/a", AttrSchema::new(ValueType::Int));
        db_sparse.define_attr(":s/b", AttrSchema::new(ValueType::Int));
        db_sparse.define_attr(":s/c", AttrSchema::many(ValueType::Int));
        let ha = db_sparse.attr_handle(":s/a").unwrap();
        let hb = db_sparse.attr_handle(":s/b").unwrap();
        let hc = db_sparse.attr_handle(":s/c").unwrap();
        let mut b = TypedTxBatch::new_fresh(3000, 1024);
        for i in 0..600u64 {
            let eid = db_sparse.alloc_eid();
            b.assert_i64(eid, ha, i as i64);
            if i % 2 == 0 {
                b.assert_i64(eid, hb, i as i64);
            } else {
                b.assert_i64(eid, hc, i as i64);
            }
        }
        db_sparse.transact_typed(&b).unwrap();
        db_sparse.flush_and_commit().unwrap();
        assert!(db_sparse.manifest.wide_groups.is_empty());
        assert!(!db_sparse.manifest.sketches.is_empty());
        assert!(!db_sparse.manifest.columnar_segments.is_empty());
    }

    let _ = std::fs::remove_dir_all(&dir);
}
