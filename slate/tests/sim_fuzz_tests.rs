use std::collections::{BTreeMap, BTreeSet};

use slate::schema::{AttrSchema, Cardinality, UniqueMode, ValueType};
use slate::block::PAGE_SIZE;
use slate::tx::{TxBuilder, TxVal, TypedTxBatch};
use slate::{
    EntityArg, FaultySimStorage, FileStorage, FindExpr, Query, QueryVal, SlateDb, SlateSnapshot,
    Storage, Term, Var,
};
use strata::strata::{StrataRef, StrataStore};

fn read_str(store: &StrataStore, r: StrataRef) -> String {
    let bytes = store.read_bytes(r).unwrap_or_default();
    String::from_utf8(bytes).unwrap_or_default()
}

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, bound: usize) -> usize {
        (self.next() % (bound as u64)) as usize
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum OracleVal {
    Int(i64),
    Str(String),
    Ref(u64),
}

#[derive(Clone, Default)]
struct OracleDb {
    // (eid, attr_name) -> ordered set of live values
    data: BTreeMap<(u64, &'static str), BTreeSet<OracleVal>>,
}

impl OracleDb {
    fn assert_one(&mut self, eid: u64, attr: &'static str, v: OracleVal) {
        let set = self.data.entry((eid, attr)).or_default();
        set.clear();
        set.insert(v);
    }

    fn assert_many(&mut self, eid: u64, attr: &'static str, v: OracleVal) {
        self.data.entry((eid, attr)).or_default().insert(v);
    }

    fn retract_val(&mut self, eid: u64, attr: &'static str, v: &OracleVal) {
        if let Some(set) = self.data.get_mut(&(eid, attr)) {
            set.remove(v);
            if set.is_empty() {
                self.data.remove(&(eid, attr));
            }
        }
    }

    fn retract_entity(&mut self, eid: u64) {
        let keys: Vec<(u64, &'static str)> = self
            .data
            .keys()
            .filter(|(e, _)| *e == eid)
            .cloned()
            .collect();
        for k in keys {
            self.data.remove(&k);
        }
        // Also retract incoming Ref(eid) edges, matching Datomic/Datalevin retractEntity semantics
        let target = OracleVal::Ref(eid);
        let all_keys: Vec<(u64, &'static str)> = self.data.keys().cloned().collect();
        for k in all_keys {
            self.retract_val(k.0, k.1, &target);
        }
    }

    fn query_attr_pairs(&self, attr: &'static str) -> BTreeSet<(u64, OracleVal)> {
        let mut out = BTreeSet::new();
        for ((e, a), vals) in &self.data {
            if *a == attr {
                for v in vals {
                    out.insert((*e, v.clone()));
                }
            }
        }
        out
    }
}

fn read_query_pairs_i64<S: Storage>(
    db: &SlateDb<S>,
    snap: Option<&SlateSnapshot>,
    attr: &str,
) -> BTreeSet<(u64, OracleVal)> {
    let q = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), attr, Term::var(1));
    let (store, root) = match snap {
        Some(sn) => sn.query(&db.storage, &q, &[]).unwrap(),
        None => db.query(&q, &[]).unwrap(),
    };
    let n = store.vec_len(root).unwrap();
    let mut out = BTreeSet::new();
    for i in 0..n {
        let row = store.vec_get(root, i).unwrap();
        let eid = db.decode_eid_val(store.vec_get(row, 0).unwrap().val).unwrap();
        let val = store.read_i64(store.vec_get(row, 1).unwrap()).unwrap();
        out.insert((eid, OracleVal::Int(val)));
    }
    out
}

fn read_query_pairs_str<S: Storage>(
    db: &SlateDb<S>,
    snap: Option<&SlateSnapshot>,
    attr: &str,
) -> BTreeSet<(u64, OracleVal)> {
    let q = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), attr, Term::var(1));
    let (store, root) = match snap {
        Some(sn) => sn.query(&db.storage, &q, &[]).unwrap(),
        None => db.query(&q, &[]).unwrap(),
    };
    let n = store.vec_len(root).unwrap();
    let mut out = BTreeSet::new();
    for i in 0..n {
        let row = store.vec_get(root, i).unwrap();
        let eid = db.decode_eid_val(store.vec_get(row, 0).unwrap().val).unwrap();
        let s = read_str(&store, store.vec_get(row, 1).unwrap());
        out.insert((eid, OracleVal::Str(s)));
    }
    out
}

fn read_query_pairs_ref<S: Storage>(
    db: &SlateDb<S>,
    snap: Option<&SlateSnapshot>,
    attr: &str,
) -> BTreeSet<(u64, OracleVal)> {
    let q = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), attr, Term::var(1));
    let (store, root) = match snap {
        Some(sn) => sn.query(&db.storage, &q, &[]).unwrap(),
        None => db.query(&q, &[]).unwrap(),
    };
    let n = store.vec_len(root).unwrap();
    let mut out = BTreeSet::new();
    for i in 0..n {
        let row = store.vec_get(root, i).unwrap();
        let eid = db.decode_eid_val(store.vec_get(row, 0).unwrap().val).unwrap();
        let dst = db.decode_eid_val(store.vec_get(row, 1).unwrap().val).unwrap();
        out.insert((eid, OracleVal::Ref(dst)));
    }
    out
}

fn verify_against_oracle<S: Storage>(
    db: &SlateDb<S>,
    snap: Option<&SlateSnapshot>,
    oracle: &OracleDb,
) {
    assert_eq!(
        read_query_pairs_i64(db, snap, ":sim/score"),
        oracle.query_attr_pairs(":sim/score"),
        "score mismatch"
    );
    assert_eq!(
        read_query_pairs_str(db, snap, ":sim/tag"),
        oracle.query_attr_pairs(":sim/tag"),
        "tag mismatch"
    );
    assert_eq!(
        read_query_pairs_str(db, snap, ":sim/secret"),
        oracle.query_attr_pairs(":sim/secret"),
        "secret mismatch"
    );
    assert_eq!(
        read_query_pairs_ref(db, snap, ":sim/friend"),
        oracle.query_attr_pairs(":sim/friend"),
        "friend mismatch"
    );
}

#[test]
fn test_differential_oracle_300_txs_mvcc_compaction_and_scrub() {
    let tmp_dir = std::env::temp_dir().join(format!("slate_sim_diff_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let db_path = tmp_dir.join("sim.slate");

    let mut rng = XorShift64(0xCAFE_BABE_1234_5678);
    let mut oracle = OracleDb::default();
    let mut saved_snaps: Vec<(SlateSnapshot, OracleDb)> = Vec::new();
    let mut scrubbed_markers: Vec<String> = Vec::new();

    {
        let mut db = SlateDb::open(FileStorage::open(&db_path).unwrap()).unwrap();
        db.define_attr(":sim/score", AttrSchema::new(ValueType::Int)).unwrap();
        db.define_attr(":sim/tag", AttrSchema::new(ValueType::Str)).unwrap();
        db.define_attr(":sim/secret", AttrSchema::new(ValueType::Str)).unwrap();
        let mut uid_s = AttrSchema::new(ValueType::Str).unique(UniqueMode::Identity);
        let _ = &mut uid_s;
        db.define_attr(":sim/uid", uid_s).unwrap();
        let mut friend_s = AttrSchema::new(ValueType::Ref);
        friend_s.cardinality = Cardinality::Many;
        db.define_attr(":sim/friend", friend_s).unwrap();

        let n_entities = 60u64;
        for eid in 1..=n_entities {
            assert_eq!(db.alloc_eid(), eid);
        }

        let tags = ["alpha", "beta", "gamma_long_tag_01", "delta_long_tag_02"];
        for step in 0..320usize {
            let eid = (rng.range(n_entities as usize) + 1) as u64;
            let op = rng.range(10);
            let mut tx = TxBuilder::new();
            match op {
                0..=3 => {
                    // Assert / overwrite score & tag (tests inline + long strings + Card::One overwrite)
                    let score = (rng.next() % 10_000) as i64 - 5_000;
                    let tag = tags[rng.range(tags.len())];
                    tx = tx
                        .assert(EntityArg::Id(eid), ":sim/score", score)
                        .assert(EntityArg::Id(eid), ":sim/tag", tag);
                    oracle.assert_one(eid, ":sim/score", OracleVal::Int(score));
                    oracle.assert_one(eid, ":sim/tag", OracleVal::Str(tag.to_string()));
                }
                4..=5 => {
                    // Cardinality::Many Ref edges
                    let dst = (rng.range(n_entities as usize) + 1) as u64;
                    tx = tx.assert(EntityArg::Id(eid), ":sim/friend", TxVal::Ref(EntityArg::Id(dst)));
                    oracle.assert_many(eid, ":sim/friend", OracleVal::Ref(dst));
                }
                6 => {
                    // Retract specific friend edge if present
                    let friends: Vec<OracleVal> = oracle
                        .data
                        .get(&(eid, ":sim/friend"))
                        .map(|s| s.iter().cloned().collect())
                        .unwrap_or_default();
                    if let Some(OracleVal::Ref(dst)) = friends.first().cloned() {
                        tx = tx.retract(EntityArg::Id(eid), ":sim/friend", TxVal::Ref(EntityArg::Id(dst)));
                        oracle.retract_val(eid, ":sim/friend", &OracleVal::Ref(dst));
                    } else {
                        let score = (step as i64) * 7;
                        tx = tx.assert(EntityArg::Id(eid), ":sim/score", score);
                        oracle.assert_one(eid, ":sim/score", OracleVal::Int(score));
                    }
                }
                7 => {
                    // Insert sensitive marker
                    let secret = format!("TOPSECRET_KEY_{:04}_{:04}", eid, step);
                    tx = tx.assert(EntityArg::Id(eid), ":sim/secret", secret.clone());
                    oracle.assert_one(eid, ":sim/secret", OracleVal::Str(secret));
                }
                8 if step >= 200 => {
                    // Phase B: Secure-retract an entity that currently has a secret
                    // (Note: retract_secure invokes compact_scrub, which physically erases old pages!)
                    let victim = oracle
                        .data
                        .iter()
                        .find_map(|((e, a), _)| if *a == ":sim/secret" { Some(*e) } else { None });
                    if let Some(veid) = victim {
                        if let Some(vals) = oracle.data.get(&(veid, ":sim/secret")) {
                            for v in vals {
                                if let OracleVal::Str(s) = v {
                                    scrubbed_markers.push(s.clone());
                                }
                            }
                        }
                        tx = tx.retract_secure(EntityArg::Id(veid));
                        oracle.retract_entity(veid);
                    } else {
                        let uid = format!("uid-{eid}");
                        tx = tx.assert(EntityArg::Id(eid), ":sim/uid", uid);
                    }
                }
                _ => {
                    // Lookup-ref upsert via Unique::Identity
                    let uid = format!("uid-{eid}");
                    let score = (rng.next() % 500) as i64;
                    tx = tx
                        .assert(EntityArg::Id(eid), ":sim/uid", uid)
                        .assert(EntityArg::Id(eid), ":sim/score", score);
                    oracle.assert_one(eid, ":sim/score", OracleVal::Int(score));
                }
            }

            db.transact(tx).unwrap();

            if step < 200 && step % 32 == 31 {
                saved_snaps.push((db.snapshot(), oracle.clone()));
            }
            if step == 120 {
                db.auto_tune_roaring(16, 10).unwrap();
            }
            if step == 180 {
                db.compact_columnar().unwrap();
                db.build_sketches().unwrap();
            }
            if step == 199 {
                // Verify ALL Phase-A historical MVCC snapshots remain valid across roaring + columnar + sketches!
                for (snap, snap_oracle) in &saved_snaps {
                    verify_against_oracle(&db, Some(snap), snap_oracle);
                }
                saved_snaps.clear();
            }
            if step == 260 {
                db.compact_scrub().unwrap();
            }
            if step % 80 == 79 {
                verify_against_oracle(&db, None, &oracle);
                db.verify_all_checksums().unwrap();
            }
        }

        // Final scrub + live verification + checksum verification
        db.compact_scrub().unwrap();
        db.compact_columnar().unwrap();
        db.verify_all_checksums().unwrap();
        verify_against_oracle(&db, None, &oracle);

        // Verify columnar range scan agrees with oracle on :sim/score [0..=2000]
        let (col_eids, _, _) = db.scan_attr_columnar_i64(":sim/score", 0, 2000).unwrap();
        let col_set: BTreeSet<u64> = col_eids.into_iter().map(|(e, _)| e).collect();
        let expected_set: BTreeSet<u64> = oracle
            .query_attr_pairs(":sim/score")
            .into_iter()
            .filter_map(|(e, v)| match v {
                OracleVal::Int(i) if (0..=2000).contains(&i) => Some(e),
                _ => None,
            })
            .collect();
        assert_eq!(col_set, expected_set);
    }

    // Confirm scrubbed secret strings are physically absent from the file on disk!
    assert!(!scrubbed_markers.is_empty());
    let file_bytes = std::fs::read(&db_path).unwrap();
    for secret in &scrubbed_markers {
        assert!(
            !file_bytes.windows(secret.len()).any(|w| w == secret.as_bytes()),
            "secure_scrub failed to zero out secret: {secret}"
        );
    }

    // Reopen persisted file and re-verify against final oracle
    {
        let db2 = SlateDb::open(FileStorage::open(&db_path).unwrap()).unwrap();
        db2.verify_all_checksums().unwrap();
        verify_against_oracle(&db2, None, &oracle);
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_faulty_sim_storage_multi_seed_crash_recovery() {
    for seed_idx in 1..=12u64 {
        let seed = 0x900D_0000u64 + seed_idx * 7919;
        let mut rng = XorShift64(seed);
        let mut oracle: BTreeMap<u64, i64> = BTreeMap::new();
        let mut sim = FaultySimStorage::new(seed);
        let mut db = SlateDb::open(sim).unwrap();
        db.define_attr(":v", AttrSchema::new(ValueType::Int)).unwrap();
        db.define_attr(":tag", AttrSchema::new(ValueType::Str)).unwrap();

        let mut next_eid = 1u64;
        for step in 0..40usize {
            let op = rng.range(5);
            if op < 3 {
                let eid = if next_eid <= 10 || rng.range(2) == 0 {
                    let id = db.alloc_eid();
                    assert_eq!(id, next_eid);
                    next_eid += 1;
                    id
                } else {
                    (rng.range((next_eid - 1) as usize) + 1) as u64
                };
                let val = (rng.next() % 100_000) as i64;
                let tag = format!("seed{seed_idx}_step{step}_eid{eid}");
                db.transact(
                    TxBuilder::new()
                        .assert(EntityArg::Id(eid), ":v", val)
                        .assert(EntityArg::Id(eid), ":tag", tag),
                )
                .unwrap();
                oracle.insert(eid, val);
            } else if op == 3 {
                db.flush_and_commit().unwrap();
            } else {
                // Inject partial/unflushed garbage pages above durable superblock and simulate power loss!
                let np = db.superblock.next_page;
                for off in 0..3u64 {
                    let mut junk = [0x5Au8; PAGE_SIZE];
                    junk[0] = (seed_idx ^ off) as u8;
                    db.storage.write_page(np + off, &junk).unwrap();
                }
                db.storage.crash_and_recover();
                sim = db.storage;
                db = SlateDb::open(sim).unwrap();
                db.verify_all_checksums().unwrap();
            }
        }

        // Verify all committed oracle entries survived all crashes
        db.verify_all_checksums().unwrap();
        let q = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
            .where_pat(Term::var(0), ":v", Term::var(1));
        let (store, root) = db.query(&q, &[]).unwrap();
        let mut actual: BTreeMap<u64, i64> = BTreeMap::new();
        for i in 0..store.vec_len(root).unwrap() {
            let row = store.vec_get(root, i).unwrap();
            let eid = db.decode_eid_val(store.vec_get(row, 0).unwrap().val).unwrap();
            let v = store.read_i64(store.vec_get(row, 1).unwrap()).unwrap();
            actual.insert(eid, v);
        }
        assert_eq!(actual, oracle, "seed {seed_idx} post-crash oracle mismatch");

        // Flush to SSTable and inject bit-rot on an SSTable page -> must detect corruption!
        db.flush_and_commit().unwrap();
        if let Some(blk) = db.manifest.eav.l0.first().and_then(|seg| seg.first()).cloned() {
            let page_id = blk.page_id;
            assert!(db.storage.inject_bit_rot(page_id, 64));
            assert!(
                db.verify_all_checksums().is_err(),
                "bit-rot on SSTable page {page_id} was not detected"
            );
        }
    }
}

#[test]
fn test_query_equivalence_wcoj_roaring_columnar_and_rules() {
    let mut rng = XorShift64(0xDEAD_BEEF_4242);
    let mut db = SlateDb::open_in_memory().unwrap();
    let mut edge_schema = AttrSchema::new(ValueType::Ref);
    edge_schema.cardinality = Cardinality::Many;
    db.define_attr(":edge", edge_schema).unwrap();
    db.define_attr(":kind", AttrSchema::new(ValueType::Str)).unwrap();
    db.define_attr(":w", AttrSchema::new(ValueType::Int)).unwrap();

    let h_edge = db.attr_handle(":edge").unwrap();
    let h_kind = db.attr_handle(":kind").unwrap();
    let h_w = db.attr_handle(":w").unwrap();

    let n = 45u64;
    let mut edges: BTreeSet<(u64, u64)> = BTreeSet::new();
    let mut kinds: BTreeMap<u64, &'static str> = BTreeMap::new();
    let mut weights: BTreeMap<u64, i64> = BTreeMap::new();

    let mut batch = TypedTxBatch::new_fresh(2048, 32768);
    for u in 1..=n {
        assert_eq!(db.alloc_eid(), u);
        let k = if u % 3 == 0 { "hub" } else { "leaf" };
        let w = (u as i64) * 10 - 150;
        kinds.insert(u, k);
        weights.insert(u, w);
        batch.assert_str(u, h_kind, k);
        batch.assert_i64(u, h_w, w);
        for _ in 0..8 {
            let v = (rng.range(n as usize) + 1) as u64;
            if u != v && edges.insert((u, v)) {
                batch.assert_ref(u, h_edge, v);
            }
        }
    }
    db.transact_typed(&batch).unwrap();

    // 1. WCOJ filtered triangle equivalence against brute-force triple loop
    let mut expected_tris: BTreeSet<(u64, u64, u64)> = BTreeSet::new();
    for &(a, b) in &edges {
        if kinds.get(&a) != Some(&"hub") {
            continue;
        }
        for c in 1..=n {
            if edges.contains(&(b, c)) && edges.contains(&(a, c)) {
                expected_tris.insert((a, b, c));
            }
        }
    }
    let q_tri = Query::find_rel(vec![
        FindExpr::Var(Var(0)),
        FindExpr::Var(Var(1)),
        FindExpr::Var(Var(2)),
    ])
    .where_pat(Term::var(0), ":kind", Term::val(QueryVal::Str("hub".to_string())))
    .where_pat(Term::var(0), ":edge", Term::var(1))
    .where_pat(Term::var(1), ":edge", Term::var(2))
    .where_pat(Term::var(0), ":edge", Term::var(2));

    let (st, rt) = db.query(&q_tri, &[]).unwrap();
    let mut got_tris: BTreeSet<(u64, u64, u64)> = BTreeSet::new();
    for i in 0..st.vec_len(rt).unwrap() {
        let row = st.vec_get(rt, i).unwrap();
        let a = db.decode_eid_val(st.vec_get(row, 0).unwrap().val).unwrap();
        let b = db.decode_eid_val(st.vec_get(row, 1).unwrap().val).unwrap();
        let c = db.decode_eid_val(st.vec_get(row, 2).unwrap().val).unwrap();
        got_tris.insert((a, b, c));
    }
    assert_eq!(got_tris, expected_tris);

    // 2. Roaring equivalence: query before & after build_roaring_for_attr must match!
    let q_kind_hub = Query::find_rel(vec![FindExpr::Var(Var(0)), FindExpr::Var(Var(1))])
        .where_pat(Term::var(0), ":kind", Term::val("hub"))
        .where_pat(Term::var(0), ":w", Term::var(1));
    let (s_no_roar, r_no_roar) = db.query(&q_kind_hub, &[]).unwrap();
    db.build_roaring_for_attr(":kind").unwrap();
    let (s_roar, r_roar) = db.query(&q_kind_hub, &[]).unwrap();
    assert_eq!(
        s_no_roar.vec_len(r_no_roar).unwrap(),
        s_roar.vec_len(r_roar).unwrap()
    );
    assert_eq!(
        s_roar.vec_len(r_roar).unwrap(),
        kinds.values().filter(|&&k| k == "hub").count() as u64
    );

    // 3. Columnar compaction + zone-map range scan equivalence
    db.compact_columnar().unwrap();
    let (zm_eids, _, _) = db.scan_attr_columnar_i64(":w", -50, 120).unwrap();
    let zm_set: BTreeSet<u64> = zm_eids.into_iter().map(|(e, _)| e).collect();
    let expected_w: BTreeSet<u64> = weights
        .iter()
        .filter_map(|(&u, &w)| if (-50..=120).contains(&w) { Some(u) } else { None })
        .collect();
    assert_eq!(zm_set, expected_w);
}
