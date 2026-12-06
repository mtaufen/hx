use std::sync::Arc;
use std::time::Instant;
use slate::query_ast::{FindExpr, PredOp, Query, QueryVal, RuleDef, RuleSet, Term, Var};
use slate::schema::{AttrSchema, Cardinality, ValueType};
use slate::storage::FileStorage;
use slate::tx::TypedTxBatch;
use slate::{EntityArg, GroupCommitDb, PullSpec, QueryScratch, SlateDb, TxBuilder};
use strata::strata::StrataStore;

fn main() {
    println!("=== SLATE Comprehensive Workload Benchmark (--release, LTO=thin) ===");
    let tmp_dir = std::env::temp_dir().join(format!("slate_bench_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();

    // =========================================================================
    // 1. Ingestion Spectrum: TxBuilder vs TypedTxBatch vs Zero-Copy STRATA
    // =========================================================================
    let n_entities = 10_000usize;
    let mut db = SlateDb::open_in_memory().unwrap();
    db.define_attr(":u/id", AttrSchema::new(ValueType::Int));
    db.define_attr(":u/name", AttrSchema::new(ValueType::Str));
    db.define_attr(":u/score", AttrSchema::new(ValueType::Int));

    let t0 = Instant::now();
    let mut tx = TxBuilder::new();
    for i in 0..n_entities {
        let tid = -((i as i64) + 1);
        tx.push_assert(EntityArg::Temp(tid), ":u/id", i as i64);
        tx.push_assert(EntityArg::Temp(tid), ":u/name", format!("user_{:05}", i));
        tx.push_assert(EntityArg::Temp(tid), ":u/score", (i % 1000) as i64);
    }
    let rep = db.transact(tx).unwrap();
    let dt_ingest = t0.elapsed();
    println!(
        "1a. TxBuilder ingest {} datoms: {:?} ({:.0} datoms/sec)",
        rep.datoms_asserted,
        dt_ingest,
        rep.datoms_asserted as f64 / dt_ingest.as_secs_f64()
    );

    let mut db_typed = SlateDb::open_in_memory().unwrap();
    db_typed.define_attr(":u/id", AttrSchema::new(ValueType::Int));
    db_typed.define_attr(":u/name", AttrSchema::new(ValueType::Str));
    db_typed.define_attr(":u/score", AttrSchema::new(ValueType::Int));
    let h_id = db_typed.attr_handle(":u/id").unwrap();
    let h_name = db_typed.attr_handle(":u/name").unwrap();
    let h_score = db_typed.attr_handle(":u/score").unwrap();
    let mut batch = TypedTxBatch::new_fresh(n_entities * 3, n_entities * 12);
    let mut names_buf = String::with_capacity(n_entities * 12);
    use std::fmt::Write as _;
    for i in 0..n_entities {
        let eid = db_typed.alloc_eid();
        names_buf.clear();
        let _ = write!(&mut names_buf, "user_{:05}", i);
        batch.assert_i64(eid, h_id, i as i64);
        batch.assert_str(eid, h_name, &names_buf);
        batch.assert_i64(eid, h_score, (i % 1000) as i64);
    }
    let t_typed = Instant::now();
    let rep_t = db_typed.transact_typed(&batch).unwrap();
    let dt_typed = t_typed.elapsed();
    println!(
        "1b. TypedTxBatch ingest {} datoms: {:?} ({:.0} datoms/sec)",
        rep_t.datoms_asserted,
        dt_typed,
        rep_t.datoms_asserted as f64 / dt_typed.as_secs_f64()
    );

    let mut db2 = SlateDb::open_in_memory().unwrap();
    db2.define_attr(":u/id", AttrSchema::new(ValueType::Int));
    db2.define_attr(":u/name", AttrSchema::new(ValueType::Str));
    db2.define_attr(":u/score", AttrSchema::new(ValueType::Int));
    let mut ext = StrataStore::new();
    let mut recs = Vec::with_capacity(n_entities);
    for i in 0..n_entities {
        let vid = ext.int(i as i64).unwrap();
        let vname = ext.str_bytes(format!("user_{:05}", i).as_bytes()).unwrap();
        let vscore = ext.int((i % 1000) as i64).unwrap();
        let r = ext
            .record_new(&[(b":u/id", vid), (b":u/name", vname), (b":u/score", vscore)])
            .unwrap();
        recs.push(r);
    }
    let vec_ref = ext.vec_from_slice(&recs).unwrap();
    ext.freeze();
    let t1 = Instant::now();
    let (_, rep2) = db2.transact_strata(&ext, vec_ref).unwrap();
    let dt_strata = t1.elapsed();
    println!(
        "1c. Zero-copy STRATA ingest {} datoms: {:?} ({:.0} datoms/sec)",
        rep2.datoms_asserted,
        dt_strata,
        rep2.datoms_asserted as f64 / dt_strata.as_secs_f64()
    );

    // =========================================================================
    // 2. OLTP Point Lookup, PreparedQuery AVE Range, PullMany & GroupCommitDb
    // =========================================================================
    let q_range = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":u/score", Term::var(1))
        .where_pred(PredOp::Ge, Term::var(1), Term::val(990))
        .where_pat(Term::var(0), ":u/name", Term::var(2));
    let prep = db.prepare(&q_range);
    let mut scratch = QueryScratch::new();
    let iters = 50usize;
    let t2 = Instant::now();
    let mut hit_count = 0u64;
    for _ in 0..iters {
        let (s, r) = prep.execute(&db, &[], &mut scratch).unwrap();
        hit_count = s.vec_len(r).unwrap();
    }
    println!(
        "2a. PreparedQuery AVE range + join ({} hits): {:?}/query",
        hit_count,
        t2.elapsed() / (iters as u32)
    );

    let eids: Vec<u64> = (1..=1000).collect();
    let spec = PullSpec::new()
        .with_id()
        .field(":u/id")
        .field(":u/name")
        .field(":u/score");
    let t3 = Instant::now();
    let (ps, pr) = db.pull_many(&eids, &spec).unwrap();
    println!(
        "2b. PullMany {} entities (interned Shape): {:?} (vec_len={:?})",
        eids.len(),
        t3.elapsed(),
        ps.vec_len(pr)
    );

    let gc_path = tmp_dir.join("group_commit.slate");
    let st_gc = FileStorage::open(&gc_path).unwrap();
    let mut db_gc = SlateDb::open(st_gc).unwrap();
    db_gc.define_attr(":oltp/k", AttrSchema::new(ValueType::Int));
    db_gc.define_attr(":oltp/v", AttrSchema::new(ValueType::Str));
    let gc = Arc::new(GroupCommitDb::new(db_gc));
    let t_gc = Instant::now();
    let mut handles = Vec::new();
    for tid in 0..4u64 {
        let gc_c = Arc::clone(&gc);
        handles.push(std::thread::spawn(move || {
            for j in 0..25u64 {
                let id = tid * 1000 + j + 1;
                gc_c.transact(
                    TxBuilder::new()
                        .assert(EntityArg::Id(id), ":oltp/k", id as i64)
                        .assert(EntityArg::Id(id), ":oltp/v", "ok"),
                )
                .unwrap();
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let dt_gc = t_gc.elapsed();
    println!(
        "2c. GroupCommitDb 4 threads x 25 FileStorage fsync txs (100 txs): {:?} ({:.0} tx/sec)",
        dt_gc,
        100.0 / dt_gc.as_secs_f64()
    );

    // =========================================================================
    // 3. Datalog Cyclic Triangles (WCOJ Leapfrog Triejoin) & Recursive Rules
    // =========================================================================
    let mut db_g = SlateDb::open_in_memory().unwrap();
    let mut s_edge = AttrSchema::new(ValueType::Ref);
    s_edge.cardinality = Cardinality::Many;
    db_g.define_attr(":g/to", s_edge);
    let h_to = db_g.attr_handle(":g/to").unwrap();
    let mut g_batch = TypedTxBatch::new_fresh(25_000, 1024);
    for i in 1..=5_000u64 {
        let _ = db_g.alloc_eid();
        g_batch.assert_ref(i, h_to, (i % 5_000) + 1);
        g_batch.assert_ref(i, h_to, ((i + 1) % 5_000) + 1);
    }
    for t in 0..200u64 {
        let a = 1 + t * 4;
        let b = a + 1;
        let c = a + 2;
        g_batch.assert_ref(a, h_to, b);
        g_batch.assert_ref(b, h_to, c);
        g_batch.assert_ref(a, h_to, c);
    }
    db_g.transact_typed(&g_batch).unwrap();
    db_g.build_sketches().unwrap();

    let q_tri = Query::find_rel(vec![
        FindExpr::Var(Var(0)),
        FindExpr::Var(Var(1)),
        FindExpr::Var(Var(2)),
    ])
    .where_pat(Term::var(0), ":g/to", Term::var(1))
    .where_pat(Term::var(1), ":g/to", Term::var(2))
    .where_pat(Term::var(0), ":g/to", Term::var(2));
    let t_wcoj = Instant::now();
    let (sg, rg) = db_g.query(&q_tri, &[]).unwrap();
    println!(
        "3a. WCOJ Triangle join (~10.6k edges, {} triangles): {:?}",
        sg.vec_len(rg).unwrap(),
        t_wcoj.elapsed()
    );

    let mut rules = RuleSet::new()
        .add(RuleDef {
            name: "reach".into(),
            head_vars: vec![Var(0), Var(1)],
            body: vec![slate::WhereClause::Pattern {
                e: Term::var(0),
                a: slate::AttrSpec::Name(":g/to".into()),
                v: Term::var(1),
            }],
        })
        .add(RuleDef {
            name: "reach".into(),
            head_vars: vec![Var(0), Var(2)],
            body: vec![
                slate::WhereClause::Pattern {
                    e: Term::var(0),
                    a: slate::AttrSpec::Name(":g/to".into()),
                    v: Term::var(1),
                },
                slate::WhereClause::RuleCall {
                    name: "reach".into(),
                    args: vec![Term::var(1), Term::var(2)],
                },
            ],
        });
    let q_rec = Query::find_rel(vec![FindExpr::Var(Var(1))])
        .with_rules(rules)
        .where_rule("reach", vec![Term::val(1i64), Term::var(1)]);
    // Run on a smaller 300-node cyclic graph for recursive closure benchmark
    let mut db_rec = SlateDb::open_in_memory().unwrap();
    db_rec.define_attr(":g/to", s_edge);
    let hr = db_rec.attr_handle(":g/to").unwrap();
    let mut rbatch = TypedTxBatch::new_fresh(600, 256);
    for i in 1..=200u64 {
        let _ = db_rec.alloc_eid();
        rbatch.assert_ref(i, hr, (i % 200) + 1);
    }
    db_rec.transact_typed(&rbatch).unwrap();
    let t_rec = Instant::now();
    let (sr, rr) = db_rec.query(&q_rec, &[]).unwrap();
    println!(
        "3b. Recursive Datalog closure (200-node cycle, {} reachable): {:?}",
        sr.vec_len(rr).unwrap(),
        t_rec.elapsed()
    );

    // =========================================================================
    // 4. Columnar Zone-Map Pruning, WideGroup, Roaring, Morsel & Time-Series
    // =========================================================================
    let mut db_an = SlateDb::open_in_memory().unwrap();
    db_an.define_attr(":m/ts", AttrSchema::new(ValueType::Int));
    db_an.define_attr(":m/val", AttrSchema::new(ValueType::Int));
    db_an.define_attr(":m/country", AttrSchema::new(ValueType::Str));
    db_an.define_attr(":m/tier", AttrSchema::new(ValueType::Str));
    let hm_ts = db_an.attr_handle(":m/ts").unwrap();
    let hm_val = db_an.attr_handle(":m/val").unwrap();
    let hm_country = db_an.attr_handle(":m/country").unwrap();
    let hm_tier = db_an.attr_handle(":m/tier").unwrap();
    db_an.enable_time_partitioning(":m/ts", 4_000).unwrap();

    for seg_i in 0..16u64 {
        let mut b = TypedTxBatch::new_fresh(8_000, 32_768);
        for j in 0..2_000u64 {
            let idx = seg_i * 2_000 + j;
            let eid = db_an.alloc_eid();
            b.assert_i64(eid, hm_ts, idx as i64);
            b.assert_i64(eid, hm_val, (idx % 100) as i64);
            b.assert_str(eid, hm_country, if idx % 5 == 0 { "US" } else { "EU" });
            b.assert_str(eid, hm_tier, if idx % 4 == 0 { "pro" } else { "free" });
        }
        db_an.transact_typed(&b).unwrap();
    }
    db_an
        .define_wide_group("metrics", &[":m/ts", ":m/val", ":m/country", ":m/tier"])
        .unwrap();
    let n_segs = db_an.compact_columnar().unwrap();
    let n_wide = db_an.compact_wide_groups().unwrap();
    db_an.auto_tune_roaring(16, 100).unwrap();

    let q_zm = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":m/ts", Term::var(1))
        .where_pred(PredOp::Ge, Term::var(1), Term::val(31_000i64));
    let t_zm = Instant::now();
    let (sz, rz) = db_an.query(&q_zm, &[]).unwrap();
    println!(
        "4a. Columnar zone-map pruning ({} segs, 32k rows -> {} tail hits): {:?}",
        n_segs,
        sz.vec_len(rz).unwrap(),
        t_zm.elapsed()
    );

    let q_roar = Query::find_rel(vec![FindExpr::Var(Var(0))])
        .where_pat(Term::var(0), ":m/country", Term::val("US"))
        .where_pat(Term::var(0), ":m/tier", Term::val("pro"));
    let t_roar = Instant::now();
    let (sro, rro) = db_an.query(&q_roar, &[]).unwrap();
    println!(
        "4b. RoaringBitmap multi-predicate intersection ({} hits / 32k): {:?}",
        sro.vec_len(rro).unwrap(),
        t_roar.elapsed()
    );

    let q_wide = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1)), FindExpr::Var(Var(2))])
        .where_pat(Term::var(0), ":m/ts", Term::var(1))
        .where_pat(Term::var(0), ":m/val", Term::var(2))
        .where_pat(Term::var(0), ":m/country", Term::val("US"));
    let t_wide = Instant::now();
    let (sw, rw) = db_an.query(&q_wide, &[]).unwrap();
    println!(
        "4c. WideGroup ({} groups) + Morsel-parallel 3-attr scan ({} hits / 32k): {:?}",
        n_wide,
        sw.vec_len(rw).unwrap(),
        t_wide.elapsed()
    );

    let t_drop = Instant::now();
    let dropped = db_an.drop_older_than(16_000).unwrap();
    println!(
        "4d. Time-series drop_older_than (<16k, dropped {} entities): {:?}",
        dropped,
        t_drop.elapsed()
    );

    // =========================================================================
    // 5. M6 Out-of-Line CAS Blob Store & Long-Key Prefix Index (> 14B)
    // =========================================================================
    let blob_path = tmp_dir.join("blob_longkey.slate");
    let mut db_m6 = SlateDb::open(FileStorage::open(&blob_path).unwrap()).unwrap();
    db_m6.define_attr(":obj/key", AttrSchema::new(ValueType::Str));
    let mut blob_sc = AttrSchema::new(ValueType::Bin);
    blob_sc.noindex = true;
    db_m6.define_attr(":obj/blob", blob_sc);

    // 5a. Stream 2 MB incompressible binary + 2 MB compressible log via put_blob_datom
    let mut rand_blob = vec![0u8; 2 * 1024 * 1024];
    let mut seed: u64 = 0x1234_5678_9ABC_DEF0;
    for chunk in rand_blob.chunks_exact_mut(8) {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        chunk.copy_from_slice(&seed.to_le_bytes());
    }
    let e_blob = db_m6.alloc_eid();
    let t_bput = Instant::now();
    let mut cursor = std::io::Cursor::new(rand_blob.as_slice());
    db_m6.put_blob_datom(e_blob, ":obj/blob", &mut cursor, false).unwrap();
    println!(
        "5a. M6 put_blob_datom (2 MiB raw CAS chunks -> FileStorage): {:?}",
        t_bput.elapsed()
    );

    let t_brng = Instant::now();
    let mut rng_ok = 0usize;
    for k in 0..20usize {
        let off = 262_000 + (k as u64) * 512;
        let sl = db_m6.get_blob_range(e_blob, ":obj/blob", off, 4096).unwrap();
        rng_ok += sl.len();
    }
    println!(
        "5b. M6 get_blob_range (20 x 4 KiB cross-chunk BLAKE3-verified reads, {}B): {:?}/read",
        rng_ok,
        t_brng.elapsed() / 20
    );

    // 5c. Insert 10,000 deep S3 paths sharing a 24-byte prefix & query via LongKeyIndex
    let h_key = db_m6.attr_handle(":obj/key").unwrap();
    let mut lbatch = TypedTxBatch::new_fresh(10_000, 640_000);
    let mut path_buf = String::with_capacity(80);
    for i in 0..10_000u64 {
        let eid = db_m6.alloc_eid();
        path_buf.clear();
        let shard = if i % 50 == 0 { "hot-shard" } else { "cold-shard" };
        let _ = write!(&mut path_buf, "/tenant-9988/bucket-a/{shard}/sub/{i:05}/part.parquet");
        lbatch.assert_str(eid, h_key, &path_buf);
    }
    db_m6.transact_typed(&lbatch).unwrap();

    let t_lp = Instant::now();
    let mut found = 0usize;
    for _ in 0..100 {
        found = db_m6
            .list_prefix(":obj/key", "/tenant-9988/bucket-a/hot-shard/sub/", 200)
            .unwrap()
            .len();
    }
    println!(
        "5c. M6 LongKeyIndex list_prefix (>14B shared prefix, {} hits / 10k paths): {:?}/scan",
        found,
        t_lp.elapsed() / 100
    );

    let q_pref = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":obj/key", Term::var(1))
        .where_pred(
            PredOp::StrStartsWith,
            Term::var(1),
            Term::Const(QueryVal::Str("/tenant-9988/bucket-a/hot-shard/sub/".into())),
        );
    let t_qp = Instant::now();
    let (sqp, rqp) = db_m6.query(&q_pref, &[]).unwrap();
    println!(
        "5d. M6 Datalog StrStartsWith (>14B pushdown via LongKeyIndex, {} hits): {:?}",
        sqp.vec_len(rqp).unwrap(),
        t_qp.elapsed()
    );

    // =========================================================================
    // 6. Persistence Reopen, Deep Integrity Verification & Secure Scrub
    // =========================================================================
    db_m6.flush_and_commit().unwrap();
    drop(db_m6);

    let t_open = Instant::now();
    let mut db_reopen = SlateDb::open(FileStorage::open(&blob_path).unwrap()).unwrap();
    println!("6a. FileStorage reopen (Manifest + SLLPK1 + SLBLB1 + WAL): {:?}", t_open.elapsed());

    let t_ver = Instant::now();
    db_reopen.verify_all_checksums().unwrap();
    println!("6b. verify_all_checksums() (blocks + arena + 2 MiB blob chunks): {:?}", t_ver.elapsed());

    let t_scrub = Instant::now();
    db.compact_scrub().unwrap();
    println!("6c. compact_scrub() (10k-entity DB vacuum + zero-wipe): {:?}", t_scrub.elapsed());

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

