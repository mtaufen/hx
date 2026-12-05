use std::time::{Duration, Instant};
use slate::query_ast::{
    Bind, FindExpr, PredOp, Query, QueryVal, RuleDef, RuleSet, Term, Var, WhereClause,
};
use slate::schema::{AttrSchema, ValueType};
use slate::{EntityArg, QueryScratch, SlateDb, TxBuilder, TxVal, TypedTxBatch};
use strata::strata::StrataStore;

struct Person {
    id: u64,
    name: &'static str,
    last_name: &'static str,
    sex: &'static str,
    age: i64,
    salary: i64,
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick<'a>(&mut self, s: &[&'a str]) -> &'a str {
        s[(self.next_u64() as usize) % s.len()]
    }
    fn range(&mut self, n: i64) -> i64 {
        ((self.next_u64() as usize) % (n as usize)) as i64
    }
}

fn gen_people20k() -> Vec<Person> {
    let names = ["Ivan", "Petr", "Sergei", "Oleg", "Yuri", "Dmitry", "Fedor", "Denis"];
    let last_names = ["Ivanov", "Petrov", "Sidorov", "Kovalev", "Kuznetsov", "Voronoi"];
    let sexes = ["male", "female"];
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut v: Vec<Person> = (1..=20_000u64)
        .map(|id| Person {
            id,
            name: rng.pick(&names),
            last_name: rng.pick(&last_names),
            sex: rng.pick(&sexes),
            age: rng.range(100),
            salary: rng.range(100_000),
        })
        .collect();
    // Fisher-Yates shuffle matching `(shuffle (take 20000 people))`
    for i in (1..v.len()).rev() {
        let j = (rng.next_u64() as usize) % (i + 1);
        v.swap(i, j);
    }
    v
}

fn setup_schema(db: &mut SlateDb<slate::MemStorage>) {
    db.define_attr(":follows", AttrSchema::ref_many());
    db.define_attr(":name", AttrSchema::new(ValueType::Str));
    db.define_attr(":last-name", AttrSchema::new(ValueType::Str));
    db.define_attr(":sex", AttrSchema::new(ValueType::Str));
    db.define_attr(":age", AttrSchema::new(ValueType::Int));
    db.define_attr(":salary", AttrSchema::new(ValueType::Int));
}

fn load_people(people: &[Person]) -> SlateDb<slate::MemStorage> {
    let mut db = SlateDb::open_in_memory().unwrap();
    setup_schema(&mut db);
    let mut tx = TxBuilder::new();
    for p in people {
        tx.push_assert(EntityArg::Id(p.id), ":name", p.name);
        tx.push_assert(EntityArg::Id(p.id), ":last-name", p.last_name);
        tx.push_assert(EntityArg::Id(p.id), ":sex", p.sex);
        tx.push_assert(EntityArg::Id(p.id), ":age", p.age);
        tx.push_assert(EntityArg::Id(p.id), ":salary", p.salary);
    }
    db.transact(tx).unwrap();
    db
}

fn load_wide_db(depth: u64, width: u64) -> SlateDb<slate::MemStorage> {
    fn add_node(tx: &mut TxBuilder, id: u64, depth: u64, width: u64) {
        tx.push_assert(EntityArg::Id(id), ":name", "Ivan");
        if depth > 0 {
            for k in 0..width {
                let child = id * width + k;
                tx.push_assert(EntityArg::Id(id), ":follows", TxVal::Ref(EntityArg::Id(child)));
                add_node(tx, child, depth - 1, width);
            }
        }
    }
    let mut db = SlateDb::open_in_memory().unwrap();
    setup_schema(&mut db);
    let mut tx = TxBuilder::new();
    add_node(&mut tx, 1, depth, width);
    db.transact(tx).unwrap();
    db
}

fn load_long_db(depth: u64, width: u64) -> SlateDb<slate::MemStorage> {
    let mut db = SlateDb::open_in_memory().unwrap();
    setup_schema(&mut db);
    let mut tx = TxBuilder::new();
    for x in 0..width {
        for y in 0..depth {
            let from = x * (depth + 1) + y + 1;
            let to = from + 1;
            tx.push_assert(EntityArg::Id(from), ":name", "Ivan");
            tx.push_assert(EntityArg::Id(from), ":follows", TxVal::Ref(EntityArg::Id(to)));
            tx.push_assert(EntityArg::Id(to), ":name", "Ivan");
        }
    }
    db.transact(tx).unwrap();
    db
}

/// Matching Datalevin `core/bench`: warmup 200ms, 5 repeats of 500ms, report median ms/op.
fn bench_median_ms<F: FnMut()>(warmup_ms: u64, sample_ms: u64, repeats: usize, mut f: F) -> f64 {
    let w_end = Instant::now() + Duration::from_millis(warmup_ms);
    while Instant::now() < w_end {
        f();
    }
    let mut samples = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let t0 = Instant::now();
        let end = t0 + Duration::from_millis(sample_ms);
        let mut iters = 0u64;
        loop {
            f();
            iters += 1;
            if Instant::now() >= end {
                break;
            }
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        samples.push(elapsed_ms / (iters as f64));
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    samples[repeats / 2]
}

fn bench_once_ms<F: FnMut()>(repeats: usize, mut f: F) -> f64 {
    f(); // 1 warmup
    let mut samples = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let t0 = Instant::now();
        f();
        samples.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
    samples[repeats / 2]
}

fn fmt_ms(ms: f64) -> String {
    if ms >= 10.0 {
        format!("{:.1} ms", ms)
    } else if ms >= 0.1 {
        format!("{:.2} ms", ms)
    } else {
        format!("{:.4} ms", ms)
    }
}

fn main() {
    let people = gen_people20k();

    println!("=== SLATE Datascript-Bench Parity Suite (20k entities / 100k datoms, in-memory) ===");

    // add-all (TxBuilder)
    let add_all_ms = bench_once_ms(5, || {
        let db = load_people(&people);
        std::hint::black_box(db.commit_seq());
    });
    println!("add-all (TxBuilder, 100k datoms):        {}", fmt_ms(add_all_ms));

    // add-all (TypedTxBatch, 100k datoms)
    let add_all_typed_ms = bench_once_ms(5, || {
        let mut db = SlateDb::open_in_memory().unwrap();
        setup_schema(&mut db);
        let h_name = db.attr_handle(":name").unwrap();
        let h_last = db.attr_handle(":last-name").unwrap();
        let h_sex = db.attr_handle(":sex").unwrap();
        let h_age = db.attr_handle(":age").unwrap();
        let h_sal = db.attr_handle(":salary").unwrap();
        let mut batch = TypedTxBatch::new_fresh(people.len() * 5, people.len() * 24);
        for p in &people {
            batch.assert_str(p.id, h_name, p.name);
            batch.assert_str(p.id, h_last, p.last_name);
            batch.assert_str(p.id, h_sex, p.sex);
            batch.assert_i64(p.id, h_age, p.age);
            batch.assert_i64(p.id, h_sal, p.salary);
        }
        let rep = db.transact_typed(&batch).unwrap();
        std::hint::black_box(rep.datoms_asserted);
    });
    println!("add-all (TypedTxBatch, 100k datoms):     {}", fmt_ms(add_all_typed_ms));

    // add-all-strata (zero-copy STRATA)
    let mut ext = StrataStore::new();
    let mut recs = Vec::with_capacity(people.len());
    for p in &people {
        let vid = ext.int(p.id as i64).unwrap();
        let vn = ext.str_bytes(p.name.as_bytes()).unwrap();
        let vl = ext.str_bytes(p.last_name.as_bytes()).unwrap();
        let vs = ext.str_bytes(p.sex.as_bytes()).unwrap();
        let va = ext.int(p.age).unwrap();
        let vsal = ext.int(p.salary).unwrap();
        recs.push(
            ext.record_new(&[
                (b":db/id", vid),
                (b":name", vn),
                (b":last-name", vl),
                (b":sex", vs),
                (b":age", va),
                (b":salary", vsal),
            ])
            .unwrap(),
        );
    }
    let batch = ext.vec_from_slice(&recs).unwrap();
    ext.freeze();
    let add_all_strata_ms = bench_once_ms(5, || {
        let mut db = SlateDb::open_in_memory().unwrap();
        setup_schema(&mut db);
        let (_, rep) = db.transact_strata(&ext, batch).unwrap();
        std::hint::black_box(rep.datoms_asserted);
    });
    println!("add-all (STRATA zero-copy, 100k datoms): {}", fmt_ms(add_all_strata_ms));

    // add-5 (20k single-entity transactions, MemStorage)
    let add_5_ms = bench_once_ms(3, || {
        let mut db = SlateDb::open_in_memory().unwrap();
        setup_schema(&mut db);
        for p in &people {
            let tx = TxBuilder::new()
                .assert(EntityArg::Id(p.id), ":name", p.name)
                .assert(EntityArg::Id(p.id), ":last-name", p.last_name)
                .assert(EntityArg::Id(p.id), ":sex", p.sex)
                .assert(EntityArg::Id(p.id), ":age", p.age)
                .assert(EntityArg::Id(p.id), ":salary", p.salary);
            db.transact_buffered(tx).unwrap();
        }
        db.flush_and_commit().unwrap();
        std::hint::black_box(db.commit_seq());
    });
    println!("add-5 (20k entity txs buffered->commit): {}", fmt_ms(add_5_ms));

    // retract-5 (retract 20k entities one by one, buffered -> commit)
    let retract_5_ms = bench_once_ms(3, || {
        let mut rdb = load_people(&people);
        let t0 = Instant::now();
        for p in &people {
            let tx = TxBuilder::new().retract_entity(EntityArg::Id(p.id));
            rdb.transact_buffered(tx).unwrap();
        }
        rdb.flush_and_commit().unwrap();
        std::hint::black_box((rdb.commit_seq(), t0.elapsed()));
    });
    let _ = retract_5_ms;
    // Measure retract-only time (excluding load_people setup) matching Datalevin's retract-5
    let retract_only_ms = {
        let mut samples = Vec::with_capacity(3);
        for _ in 0..4 {
            let mut rdb = load_people(&people);
            let t0 = Instant::now();
            for p in &people {
                let tx = TxBuilder::new().retract_entity(EntityArg::Id(p.id));
                rdb.transact_buffered(tx).unwrap();
            }
            rdb.flush_and_commit().unwrap();
            samples.push(t0.elapsed().as_secs_f64() * 1000.0);
        }
        samples.remove(0);
        samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
        samples[1]
    };
    println!("retract-5 (20k entity retracts->commit): {}", fmt_ms(retract_only_ms));

    let mut db = load_people(&people);

    // Queries: measure BOTH uncached `db.query(...)` (full plan+exec like Datalevin cache?=false)
    // AND `PreparedQuery::execute(...)` (reusing QueryPlan + QueryScratch)
    let q1 = Query::find_coll(FindExpr::Var(Var(0)))
        .where_pat(Term::var(0), ":name", Term::val("Ivan"));
    let q2 = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":name", Term::val("Ivan"))
        .where_pat(Term::var(0), ":age", Term::var(1));
    let q2_sw = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":age", Term::var(1))
        .where_pat(Term::var(0), ":name", Term::val("Ivan"));
    let q3 = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":name", Term::val("Ivan"))
        .where_pat(Term::var(0), ":age", Term::var(1))
        .where_pat(Term::var(0), ":sex", Term::val("male"));
    let q4 = Query::find_rel(vec![
        FindExpr::Var(Var(0)),
        FindExpr::Var(Var(1)),
        FindExpr::Var(Var(2)),
    ])
    .where_pat(Term::var(0), ":name", Term::val("Ivan"))
    .where_pat(Term::var(0), ":last-name", Term::var(1))
    .where_pat(Term::var(0), ":age", Term::var(2))
    .where_pat(Term::var(0), ":sex", Term::val("male"));
    let q5 = Query::find_rel(vec![
        FindExpr::Var(Var(1)),
        FindExpr::Var(Var(2)),
        FindExpr::Var(Var(3)),
    ])
    .where_pat(Term::var(0), ":name", Term::val("Ivan"))
    .where_pat(Term::var(0), ":age", Term::var(3))
    .where_pat(Term::var(1), ":age", Term::var(3))
    .where_pat(Term::var(1), ":last-name", Term::var(2));
    let qpred1 = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":salary", Term::var(1))
        .where_pred(PredOp::Gt, Term::var(1), Term::val(50_000));
    let qpred2 = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":salary", Term::var(1))
        .where_pred(PredOp::Gt, Term::var(1), Term::var(2));

    let run_q = |label: &str, q: &Query, binds: &[Bind]| {
        let mut scratch = QueryScratch::new();
        let prep = db.prepare(q);
        let (s, r) = prep.execute(&db, binds, &mut scratch).unwrap();
        let cnt = s.vec_len(r).unwrap_or(0);
        let ms_unprep = bench_median_ms(200, 500, 5, || {
            let res = db.query(q, binds).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        let ms_prep = bench_median_ms(200, 500, 5, || {
            let res = prep.execute(&db, binds, &mut scratch).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        println!(
            "{:<14} (hits={:<6}): query={:<10} prepared={:<10}",
            label,
            cnt,
            fmt_ms(ms_unprep),
            fmt_ms(ms_prep)
        );
    };

    run_q("q1", &q1, &[]);
    run_q("q2", &q2, &[]);
    run_q("q2-switch", &q2_sw, &[]);
    run_q("q3", &q3, &[]);
    run_q("q4", &q4, &[]);
    run_q("qpred1", &qpred1, &[]);
    run_q("qpred2", &qpred2, &[Bind::Scalar(Var(2), QueryVal::Int(50_000))]);
    {
        let (s, r) = db.query(&q5, &[]).unwrap();
        let cnt = s.vec_len(r).unwrap_or(0);
        let ms_q5 = bench_once_ms(3, || {
            let res = db.query(&q5, &[]).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        println!("{:<14} (hits={:<6}): query={:<10}", "q5", cnt, fmt_ms(ms_q5));
    }

    // Recursive rules
    let follows_rules = RuleSet::new()
        .add(RuleDef {
            name: "follows".into(),
            head_vars: vec![Var(0), Var(1)],
            body: vec![WhereClause::Pattern {
                e: Term::var(0),
                a: ":follows".into(),
                v: Term::var(1),
            }],
        })
        .add(RuleDef {
            name: "follows".into(),
            head_vars: vec![Var(0), Var(1)],
            body: vec![
                WhereClause::Pattern {
                    e: Term::var(0),
                    a: ":follows".into(),
                    v: Term::var(2),
                },
                WhereClause::RuleCall {
                    name: "follows".into(),
                    args: vec![Term::var(2), Term::var(1)],
                },
            ],
        });
    let q_rules = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .with_rules(follows_rules)
        .where_rule("follows", vec![Term::var(0), Term::var(1)]);

    let run_rule = |label: &str, rdb: &SlateDb<slate::MemStorage>| {
        let (s, r) = rdb.query(&q_rules, &[]).unwrap();
        let cnt = s.vec_len(r).unwrap_or(0);
        let ms = bench_median_ms(200, 500, 5, || {
            let res = rdb.query(&q_rules, &[]).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        println!("{:<18} (hits={:<6}): {}", label, cnt, fmt_ms(ms));
    };

    run_rule("rules-wide-3x3", &load_wide_db(3, 3));
    run_rule("rules-wide-5x3", &load_wide_db(5, 3));
    run_rule("rules-wide-7x3", &load_wide_db(7, 3));
    run_rule("rules-long-10x3", &load_long_db(10, 3));
    run_rule("rules-long-30x3", &load_long_db(30, 3));
    run_rule("rules-long-30x5", &load_long_db(30, 5));

    // M4: Roaring Bitmap Index on low-cardinality `:sex` & Columnar Compression + Zone-Map Scan
    let enabled_roaring = db.auto_tune_roaring(64, 100).unwrap();
    println!("auto_tune_roaring enabled attrs: {:?}", enabled_roaring);
    let run_roaring = |label: &str, q: &Query| {
        let pq = db.prepare(q);
        let mut scratch = slate::query::QueryScratch::new();
        let (s, r) = pq.execute(&db, &[], &mut scratch).unwrap();
        let cnt = s.vec_len(r).unwrap_or(0);
        let ms = bench_median_ms(200, 1000, 10, || {
            let res = pq.execute(&db, &[], &mut scratch).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        println!("{:<14} (hits={:<6}): query={:<10}", label, cnt, fmt_ms(ms));
    };
    run_roaring("q3-roaring", &q3);
    run_roaring("q4-roaring", &q4);

    let t_col = Instant::now();
    let segs = db.compact_columnar().unwrap();
    let col_ms = t_col.elapsed().as_secs_f64() * 1000.0;
    let (_, age_rows, age_comp, age_raw) = db.columnar_stats(":age");
    let (_, sex_rows, sex_comp, sex_raw) = db.columnar_stats(":sex");
    println!(
        "compact_columnar ({} segs) in {} | :age {} rows {} -> {} bytes ({:.1}x) | :sex {} rows {} -> {} bytes ({:.1}x)",
        segs,
        fmt_ms(col_ms),
        age_rows,
        age_raw,
        age_comp,
        age_raw as f64 / (age_comp.max(1) as f64),
        sex_rows,
        sex_raw,
        sex_comp,
        sex_raw as f64 / (sex_comp.max(1) as f64),
    );
    let ms_zm = bench_median_ms(200, 1000, 10, || {
        let (hits, scanned, pruned) = db.scan_attr_columnar_i64(":age", 40, 42).unwrap();
        std::hint::black_box((hits.len(), scanned, pruned));
    });
    let (zm_hits, zm_scanned, zm_pruned) = db.scan_attr_columnar_i64(":age", 40, 42).unwrap();
    println!(
        "columnar-zm    (hits={:<6}, scanned={}, pruned={}): {}",
        zm_hits.len(),
        zm_scanned,
        zm_pruned,
        fmt_ms(ms_zm),
    );

    // M5: HLL+Hist sketches + WCOJ Triangle Join (500 nodes, dense cyclic graph)
    let sk_cnt = db.build_sketches().unwrap();
    println!("build_sketches: {} attributes profiled (HLL + EquiDepthHist)", sk_cnt);
    {
        let mut g_db = SlateDb::open_in_memory().unwrap();
        let mut fs = AttrSchema::new(ValueType::Ref);
        fs.cardinality = slate::Cardinality::Many;
        g_db.define_attr(":edge", fs).unwrap();
        let h_edge = g_db.attr_handle(":edge").unwrap();
        let mut gb = TypedTxBatch::new_fresh(2000, 32768);
        for i in 1..=200u64 {
            g_db.alloc_eid();
            // Create 40 disjoint triangles + hub edges (cyclic WCOJ stress test)
            if i <= 120 && i % 3 == 1 {
                gb.assert_ref(i, h_edge, i + 1);
                gb.assert_ref(i + 1, h_edge, i + 2);
                gb.assert_ref(i, h_edge, i + 2);
            }
            for k in 1..=5u64 {
                let dst = ((i + k * 7) % 200) + 1;
                if dst != i {
                    gb.assert_ref(i, h_edge, dst);
                }
            }
        }
        g_db.transact_typed(&gb).unwrap();
        let q_tri = Query::find_rel(vec![
            FindExpr::Var(Var(0)),
            FindExpr::Var(Var(1)),
            FindExpr::Var(Var(2)),
        ])
        .where_pat(Term::var(0), ":edge", Term::var(1))
        .where_pat(Term::var(1), ":edge", Term::var(2))
        .where_pat(Term::var(0), ":edge", Term::var(2));
        let (st, rt) = g_db.query(&q_tri, &[]).unwrap();
        let tri_hits = st.vec_len(rt).unwrap_or(0);
        let ms_tri = bench_median_ms(200, 1000, 10, || {
            let res = g_db.query(&q_tri, &[]).unwrap();
            std::hint::black_box(res.1.val.raw);
        });
        println!("wcoj-triangle  (hits={:<6}): query={:<10}", tri_hits, fmt_ms(ms_tri));
    }
}
