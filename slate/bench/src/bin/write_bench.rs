use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;
use slate::query_ast::{FindExpr, Query, QueryVal, Term, Var};
use slate::schema::{AttrSchema, UniqueMode, ValueType};
use slate::{EntityArg, FileStorage, GroupCommitDb, QueryScratch, SlateDb, TxBuilder, TypedTxBatch};

const FIRST_NAMES: [&str; 32] = [
    "Avery", "Camila", "Charlotte", "Daniel", "Elijah", "Emma", "Ethan", "Grace",
    "Henry", "Isabella", "Jack", "James", "Layla", "Leo", "Lucas", "Maya",
    "Mia", "Noah", "Nora", "Oliver", "Olivia", "Owen", "Priya", "Ravi",
    "Sofia", "Sophia", "Theodore", "Violet", "William", "Xavier", "Yara", "Zoe",
];

const LAST_NAMES: [&str; 54] = [
    "Adams", "Ali", "Anderson", "Baker", "Brown", "Campbell", "Carter", "Chen",
    "Clark", "Davis", "Evans", "Garcia", "Green", "Hall", "Harris", "Hernandez",
    "Hill", "Jackson", "Johnson", "Jones", "Khan", "Kim", "Lee", "Lewis",
    "Martin", "Martinez", "Miller", "Moore", "Murphy", "Nguyen", "Patel", "Perez",
    "Ramirez", "Reed", "Roberts", "Robinson", "Rodriguez", "Sanchez", "Scott",
    "Singh", "Smith", "Taylor", "Thomas", "Thompson", "Turner", "Walker", "Wang",
    "White", "Williams", "Wilson", "Wong", "Wood", "Wright", "Young",
];

fn mix64(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
    value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
    value ^ (value >> 31)
}

fn format_uuid(msb: u64, lsb: u64) -> String {
    let a = (msb >> 32) as u32;
    let b = ((msb >> 16) & 0xFFFF) as u16;
    let c = (msb & 0xFFFF) as u16;
    let d = (lsb >> 48) as u16;
    let e = lsb & 0x0000_FFFF_FFFF_FFFF;
    format!("{:08x}-{:04x}-{:04x}-{:04x}-{:012x}", a, b, c, d, e)
}

struct PersonRec {
    id: String,
    first: &'static str,
    last: &'static str,
    age: i64,
}

fn person_record(seed: u64, key_slot: u64, record_version: u64) -> PersonRec {
    let x = seed.wrapping_add(key_slot);
    let y = seed.wrapping_add(key_slot.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let id = format_uuid(mix64(x), mix64(y));

    let name_hash = mix64(
        seed.wrapping_add(key_slot)
            .wrapping_add(record_version.wrapping_mul(0x9E37_79B9_7F4A_7C15)),
    );
    let age_hash = mix64(name_hash.wrapping_add(0x6A09_E667_F3BC_C909));
    let first = FIRST_NAMES[(name_hash as usize) % FIRST_NAMES.len()];
    let last = LAST_NAMES[(age_hash as usize) % LAST_NAMES.len()];
    let age = 18 + (((age_hash >> 8) % 73) as i64);
    PersonRec { id, first, last, age }
}

struct JavaRandom(u64);
impl JavaRandom {
    fn new(seed: u64) -> Self {
        Self((seed ^ 0x5DEECE66D) & ((1u64 << 48) - 1))
    }
    fn next_u32(&mut self, bound: u32) -> u32 {
        self.0 = (self.0.wrapping_mul(0x5DEECE66D).wrapping_add(0xB)) & ((1u64 << 48) - 1);
        let r = (self.0 >> 17) as u32;
        r % bound
    }
}

fn setup_schema(db: &mut SlateDb<FileStorage>) {
    db.define_attr(
        ":person/id",
        AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity),
    );
    db.define_attr(":person/first-name", AttrSchema::new(ValueType::Str));
    db.define_attr(":person/last-name", AttrSchema::new(ValueType::Str));
    db.define_attr(":person/age", AttrSchema::new(ValueType::Int));
}

fn fresh_db(path: &PathBuf) -> SlateDb<FileStorage> {
    let _ = std::fs::remove_file(path);
    let storage = FileStorage::open(path).unwrap();
    let mut db = SlateDb::open(storage).unwrap();
    setup_schema(&mut db);
    db
}

fn run_pure_write(path: &PathBuf, total: usize, batch: usize) {
    let mut db = fresh_db(path);
    let t0 = Instant::now();
    let mut lats_us = Vec::with_capacity((total + batch - 1) / batch);
    let mut seq = 0u64;
    while (seq as usize) < total {
        let mut tx = TxBuilder::new();
        let take = batch.min(total - (seq as usize));
        for k in 0..take {
            seq += 1;
            let p = person_record(42, seq * 2, seq);
            let tid = -((k as i64) + 1);
            tx.push_assert(EntityArg::Temp(tid), ":person/id", p.id);
            tx.push_assert(EntityArg::Temp(tid), ":person/first-name", p.first);
            tx.push_assert(EntityArg::Temp(tid), ":person/last-name", p.last);
            tx.push_assert(EntityArg::Temp(tid), ":person/age", p.age);
        }
        let bt0 = Instant::now();
        db.transact(tx).unwrap();
        lats_us.push(bt0.elapsed().as_secs_f64() * 1_000_000.0);
    }
    let dt = t0.elapsed();
    let file_bytes = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    lats_us.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let p50 = lats_us[lats_us.len() / 2];
    let p99 = lats_us[(lats_us.len() * 99) / 100];
    let recs_s = (total as f64) / dt.as_secs_f64();
    let txs_s = (lats_us.len() as f64) / dt.as_secs_f64();
    println!(
        "pure-write  batch={:<4} total={:<6} elapsed={:>7.1} ms  rec/s={:>9.1}  tx/s={:>8.1}  p50={:>7.0}us  p99={:>7.0}us  disk={:.2} MB",
        batch,
        total,
        dt.as_secs_f64() * 1000.0,
        recs_s,
        txs_s,
        p50,
        p99,
        (file_bytes as f64) / (1024.0 * 1024.0),
    );
    let _ = std::fs::remove_file(path);
}

fn run_mixed(path: &PathBuf, initial_total: usize, ops: usize) {
    let mut db = fresh_db(path);
    // Bulk load initial_total records in batches of 1000
    let mut seq = 0u64;
    while (seq as usize) < initial_total {
        let mut tx = TxBuilder::new();
        let take = 1000usize.min(initial_total - (seq as usize));
        for k in 0..take {
            seq += 1;
            let p = person_record(42, seq * 2, seq);
            let tid = -((k as i64) + 1);
            tx.push_assert(EntityArg::Temp(tid), ":person/id", p.id);
            tx.push_assert(EntityArg::Temp(tid), ":person/first-name", p.first);
            tx.push_assert(EntityArg::Temp(tid), ":person/last-name", p.last);
            tx.push_assert(EntityArg::Temp(tid), ":person/age", p.age);
        }
        db.transact(tx).unwrap();
    }

    let q_lookup = Query::find_rel(vec![
        FindExpr::Var(Var(0)),
        FindExpr::Var(Var(1)),
        FindExpr::Var(Var(2)),
    ])
    .where_pat(Term::var(3), ":person/id", Term::var(4))
    .where_pat(Term::var(3), ":person/first-name", Term::var(0))
    .where_pat(Term::var(3), ":person/last-name", Term::var(1))
    .where_pat(Term::var(3), ":person/age", Term::var(2));
    let prep = db.prepare(&q_lookup);
    let mut scratch = QueryScratch::new();

    let keyspace = (initial_total * 2) as u32;
    let mut r_rng = JavaRandom::new(42);
    let mut w_rng = JavaRandom::new(43);

    let t0 = Instant::now();
    let mut read_hits = 0usize;
    let mut version = seq;
    for _ in 0..ops {
        let rk = (r_rng.next_u32(keyspace) + 1) as u64;
        let rx = 42u64.wrapping_add(rk);
        let ry = 42u64.wrapping_add(rk.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let rid = format_uuid(mix64(rx), mix64(ry));
        let (s, res) = prep
            .execute(&db, &[slate::query_ast::Bind::Scalar(Var(4), QueryVal::Str(rid))], &mut scratch)
            .unwrap();
        if s.vec_len(res).unwrap_or(0) > 0 {
            read_hits += 1;
        }

        let wk = (w_rng.next_u32(keyspace) + 1) as u64;
        version += 1;
        let p = person_record(42, wk, version);
        let tx = TxBuilder::new()
            .assert(EntityArg::Temp(-1), ":person/id", p.id)
            .assert(EntityArg::Temp(-1), ":person/first-name", p.first)
            .assert(EntityArg::Temp(-1), ":person/last-name", p.last)
            .assert(EntityArg::Temp(-1), ":person/age", p.age);
        db.transact(tx).unwrap();
    }
    let dt = t0.elapsed();
    let file_bytes = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    println!(
        "mixed-50/50 init={:<6} ops={:<5} elapsed={:>7.1} ms  pairs/s={:>7.1}  read_hits={}  disk={:.2} MB",
        initial_total,
        ops,
        dt.as_secs_f64() * 1000.0,
        (ops as f64) / dt.as_secs_f64(),
        read_hits,
        (file_bytes as f64) / (1024.0 * 1024.0),
    );
    let _ = std::fs::remove_file(path);
}

fn run_group_commit(path: &PathBuf, threads: usize, total: usize, batch: usize) {
    let db = fresh_db(path);
    let gc = Arc::new(GroupCommitDb::new(db));
    let per_thread = total / threads;
    let t0 = Instant::now();
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let gc_w = Arc::clone(&gc);
        handles.push(std::thread::spawn(move || {
            let mut lats = Vec::with_capacity((per_thread + batch - 1) / batch);
            let mut done = 0usize;
            while done < per_thread {
                let take = batch.min(per_thread - done);
                let mut tx = TxBuilder::new();
                for k in 0..take {
                    let seq = ((tid * per_thread) + done + k + 1) as u64;
                    let p = person_record(42, seq * 2, seq);
                    let tid_arg = -((k as i64) + 1);
                    tx.push_assert(EntityArg::Temp(tid_arg), ":person/id", p.id);
                    tx.push_assert(EntityArg::Temp(tid_arg), ":person/first-name", p.first);
                    tx.push_assert(EntityArg::Temp(tid_arg), ":person/last-name", p.last);
                    tx.push_assert(EntityArg::Temp(tid_arg), ":person/age", p.age);
                }
                let bt0 = Instant::now();
                gc_w.transact(tx).unwrap();
                lats.push(bt0.elapsed().as_secs_f64() * 1_000_000.0);
                done += take;
            }
            lats
        }));
    }
    let mut all_lats = Vec::new();
    for h in handles {
        all_lats.extend(h.join().unwrap());
    }
    let dt = t0.elapsed();
    let actual_total = per_thread * threads;
    let file_bytes = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    all_lats.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let p50 = all_lats[all_lats.len() / 2];
    let p99 = all_lats[(all_lats.len() * 99) / 100];
    let recs_s = (actual_total as f64) / dt.as_secs_f64();
    let txs_s = (all_lats.len() as f64) / dt.as_secs_f64();
    println!(
        "group-{:<2}t  batch={:<4} total={:<6} elapsed={:>7.1} ms  rec/s={:>9.1}  tx/s={:>8.1}  p50={:>7.0}us  p99={:>7.0}us  disk={:.2} MB",
        threads,
        batch,
        actual_total,
        dt.as_secs_f64() * 1000.0,
        recs_s,
        txs_s,
        p50,
        p99,
        (file_bytes as f64) / (1024.0 * 1024.0),
    );
    drop(gc);
    let _ = std::fs::remove_file(path);
}

fn run_group_commit_typed(path: &PathBuf, threads: usize, total: usize, batch: usize) {
    let mut db = fresh_db(path);
    let h_id = db.attr_handle(":person/id").unwrap();
    let h_first = db.attr_handle(":person/first-name").unwrap();
    let h_last = db.attr_handle(":person/last-name").unwrap();
    let h_age = db.attr_handle(":person/age").unwrap();
    let gc = Arc::new(GroupCommitDb::new(db));
    let per_thread = total / threads;
    let t0 = Instant::now();
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let gc_w = Arc::clone(&gc);
        handles.push(std::thread::spawn(move || {
            let mut lats = Vec::with_capacity((per_thread + batch - 1) / batch);
            let mut done = 0usize;
            while done < per_thread {
                let take = batch.min(per_thread - done);
                let mut tb = TypedTxBatch::new_fresh(take * 4, take * 24);
                for k in 0..take {
                    let seq = ((tid * per_thread) + done + k + 1) as u64;
                    let p = person_record(42, seq * 2, seq);
                    let eid = seq + 10_000_000;
                    tb.assert_str(eid, h_id, &p.id);
                    tb.assert_str(eid, h_first, p.first);
                    tb.assert_str(eid, h_last, p.last);
                    tb.assert_i64(eid, h_age, p.age);
                }
                let bt0 = Instant::now();
                gc_w.transact_typed(tb).unwrap();
                lats.push(bt0.elapsed().as_secs_f64() * 1_000_000.0);
                done += take;
            }
            lats
        }));
    }
    let mut all_lats = Vec::new();
    for h in handles {
        all_lats.extend(h.join().unwrap());
    }
    let dt = t0.elapsed();
    let actual_total = per_thread * threads;
    let file_bytes = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    all_lats.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let p50 = all_lats[all_lats.len() / 2];
    let p99 = all_lats[(all_lats.len() * 99) / 100];
    let recs_s = (actual_total as f64) / dt.as_secs_f64();
    let txs_s = (all_lats.len() as f64) / dt.as_secs_f64();
    println!(
        "gc-typed-{:<2}t batch={:<4} total={:<6} elapsed={:>7.1} ms  rec/s={:>9.1}  tx/s={:>8.1}  p50={:>7.0}us  p99={:>7.0}us  disk={:.2} MB",
        threads,
        batch,
        actual_total,
        dt.as_secs_f64() * 1000.0,
        recs_s,
        txs_s,
        p50,
        p99,
        (file_bytes as f64) / (1024.0 * 1024.0),
    );
    drop(gc);
    let _ = std::fs::remove_file(path);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let base_dir = PathBuf::from("/tmp/slate-write-bench");
    std::fs::create_dir_all(&base_dir).unwrap();

    // Configurable totals so sync fsync benchmarks complete in reasonable time
    let total_b1: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(1_000);
    let total_b10: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10_000);
    let total_b100: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(20_000);
    let total_b1000: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(50_000);
    let mixed_ops: usize = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(1_000);

    println!("=== SLATE On-Disk Write Benchmark (FileStorage + fsync, /tmp on /dev/vda) ===");
    run_pure_write(&base_dir.join("b1.slate"), total_b1, 1);
    run_pure_write(&base_dir.join("b10.slate"), total_b10, 10);
    run_pure_write(&base_dir.join("b100.slate"), total_b100, 100);
    run_pure_write(&base_dir.join("b1000.slate"), total_b1000, 1000);
    run_mixed(&base_dir.join("mixed.slate"), 20_000, mixed_ops);
    run_group_commit(&base_dir.join("gc_16t_b1.slate"), 16, total_b10, 1);
    run_group_commit(&base_dir.join("gc_16t_b10.slate"), 16, total_b100, 10);
    run_group_commit(&base_dir.join("gc_16t_b100.slate"), 16, total_b1000, 100);
    run_group_commit(&base_dir.join("gc_32t_b100.slate"), 32, total_b1000 * 2, 100);
    run_group_commit_typed(&base_dir.join("gc_typed_16t_b100.slate"), 16, total_b1000, 100);
}
