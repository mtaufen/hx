use std::time::Instant;
use slate::query_ast::{FindExpr, PredOp, Query, Term, Var};
use slate::schema::{AttrSchema, ValueType};
use slate::{EntityArg, PullSpec, QueryScratch, SlateDb, TxBuilder};
use strata::strata::StrataStore;

fn main() {
    let n_entities = 10_000usize;

    // 1. Batch transaction ingestion (single fsync)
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
        "1. Ingest {} entities ({} datoms): {:?} ({:.0} datoms/sec)",
        n_entities,
        rep.datoms_asserted,
        dt_ingest,
        rep.datoms_asserted as f64 / dt_ingest.as_secs_f64()
    );

    // 2. STRATA zero-copy batch ingestion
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
            .record_new(&[
                (b":u/id", vid),
                (b":u/name", vname),
                (b":u/score", vscore),
            ])
            .unwrap();
        recs.push(r);
    }
    let batch = ext.vec_from_slice(&recs).unwrap();
    ext.freeze();

    let t1 = Instant::now();
    let (_, rep2) = db2.transact_strata(&ext, batch).unwrap();
    let dt_strata = t1.elapsed();
    println!(
        "2. Zero-copy STRATA ingest {} datoms: {:?} ({:.0} datoms/sec)",
        rep2.datoms_asserted,
        dt_strata,
        rep2.datoms_asserted as f64 / dt_strata.as_secs_f64()
    );

    // 3. PreparedQuery with AVE Range Push-Down (score >= 990) + QueryScratch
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
    let dt_q = t2.elapsed();
    println!(
        "3. PreparedQuery AVE range + join ({} hits): {:?}/query",
        hit_count,
        dt_q / (iters as u32)
    );

    // 4. PullMany 1,000 entities sharing single interned STRATA Shape
    let eids: Vec<u64> = (1..=1000).collect();
    let spec = PullSpec::new()
        .with_id()
        .field(":u/id")
        .field(":u/name")
        .field(":u/score");
    let t3 = Instant::now();
    let (ps, pr) = db.pull_many(&eids, &spec).unwrap();
    let dt_pull = t3.elapsed();
    println!(
        "4. PullMany {} entities (interned Shape): {:?} (vec_len={:?})",
        eids.len(),
        dt_pull,
        ps.vec_len(pr)
    );

    // 5. Full compaction + secure scrub
    let t4 = Instant::now();
    db.compact_scrub().unwrap();
    println!("5. compact_scrub(): {:?}", t4.elapsed());
}
