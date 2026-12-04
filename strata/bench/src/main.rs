use std::hint::black_box;
use std::time::{Duration, Instant};

use prost::Message as ProstMessage;
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;

use strata::hash::fast_blake3_hash as blake3_hash;
use strata::strata::{StrataRef, StrataStore};
use strata::wire::{validate_wire_dag, WireBudget, WireError};

// ============================================================================
// Harness
// ============================================================================

struct BenchResult {
    name: &'static str,
    iters: u64,
    total: Duration,
    extra: String,
}

impl BenchResult {
    fn ns_per_op(&self) -> f64 {
        self.total.as_nanos() as f64 / self.iters as f64
    }
}

fn bench<F: FnMut()>(name: &'static str, min_iters: u64, target_ms: u128, mut f: F, extra: String) -> BenchResult {
    // Warmup & rough calibration
    for _ in 0..min_iters.min(20).max(3) {
        f();
    }
    let batch_mask: u64 = if min_iters >= 2000 { 255 } else if min_iters >= 200 { 31 } else { 0 };
    let start = Instant::now();
    let mut iters: u64 = 0;
    loop {
        f();
        iters += 1;
        if (iters & batch_mask) == 0 && iters >= min_iters && start.elapsed().as_millis() >= target_ms {
            break;
        }
    }
    let total = start.elapsed();
    BenchResult { name, iters, total, extra }
}

fn print_section(title: &str) {
    println!("\n================================================================================");
    println!("{title}");
    println!("================================================================================");
    println!("{:<46} {:>12} {:>10}  {}", "Benchmark", "Time/op", "Iters", "Notes");
    println!("{}", "-".repeat(80));
}

fn fmt_ns(ns: f64) -> String {
    if ns >= 1_000_000.0 {
        format!("{:>8.2} ms", ns / 1_000_000.0)
    } else if ns >= 1_000.0 {
        format!("{:>8.2} us", ns / 1_000.0)
    } else {
        format!("{:>8.1} ns", ns)
    }
}

fn report(r: &BenchResult) {
    println!(
        "{:<46} {:>12} {:>10}  {}",
        r.name,
        fmt_ns(r.ns_per_op()),
        r.iters,
        r.extra
    );
}

fn empty_merkle_cache() -> strata::merkle::MerkleCache {
    strata::merkle::MerkleCache::new()
}

fn default_budget() -> WireBudget {
    WireBudget {
        max_expanded_nodes: 1_000_000,
        max_depth: 64,
        max_arena_words: 2_000_000,
    }
}

// ============================================================================
// Data Models: JSON (Serde) & Proto3 (Prost)
// ============================================================================

#[derive(Clone, Serialize, Deserialize, prost::Message)]
struct TelemetryEvent {
    #[prost(int64, tag = "1")]
    id: i64,
    #[prost(uint64, tag = "2")]
    ts_ns: u64,
    #[prost(bool, tag = "3")]
    ok: bool,
    #[prost(double, tag = "4")]
    latency_ms: f64,
    #[prost(string, tag = "5")]
    region: String, // <= 6 bytes ("us-e1") -> inline in STRATA!
    #[prost(string, tag = "6")]
    service: String,
    #[prost(string, tag = "7")]
    trace_id: String,
    #[prost(bytes = "vec", tag = "8")]
    payload: Vec<u8>,
    #[prost(string, repeated, tag = "9")]
    tags: Vec<String>,
}

#[derive(Clone, Serialize, Deserialize, prost::Message)]
struct ConfigBundle {
    #[prost(string, tag = "1")]
    env: String,
    #[prost(int64, tag = "2")]
    version: i64,
    #[prost(message, repeated, tag = "3")]
    events: Vec<TelemetryEvent>,
    #[prost(map = "string, int64", tag = "4")]
    quotas: std::collections::HashMap<String, i64>,
}

#[derive(Clone, Serialize, Deserialize, prost::Message)]
struct MetricSeries {
    #[prost(string, tag = "1")]
    name: String,
    #[prost(int64, repeated, tag = "2")]
    values: Vec<i64>,
}

fn sample_event(i: i64) -> TelemetryEvent {
    TelemetryEvent {
        id: 1_000_000 + i,
        ts_ns: 1_765_000_000_000_000_000u64 + (i as u64) * 1000,
        ok: i % 7 != 0,
        latency_ms: 1.25 + (i as f64) * 0.01,
        region: "us-e1".to_string(),
        service: "checkout-gateway".to_string(),
        trace_id: format!("trace-{i:08x}-deadbeef"),
        payload: vec![0xAB; 24],
        tags: vec!["prod".to_string(), "tier1".to_string(), "v2".to_string()],
    }
}

fn build_strata_event(s: &mut StrataStore, ev: &TelemetryEvent) -> StrataRef {
    let f_id = s.int(ev.id).unwrap();
    let f_ts = s.uint(ev.ts_ns).unwrap();
    let f_ok = StrataStore::bool(ev.ok);
    let f_lat = StrataStore::f64(ev.latency_ms);
    let f_reg = s.str_bytes(ev.region.as_bytes()).unwrap();
    let f_svc = s.str_bytes(ev.service.as_bytes()).unwrap();
    let f_tr = s.str_bytes(ev.trace_id.as_bytes()).unwrap();
    let f_pay = s.bin(&ev.payload).unwrap();
    let mut f_tags = StrataStore::empty_vec();
    for t in &ev.tags {
        let tv = s.str_bytes(t.as_bytes()).unwrap();
        f_tags = s.vec_push(f_tags, tv).unwrap();
    }
    s.record_new(&[
        (b"id", f_id),
        (b"ts_ns", f_ts),
        (b"ok", f_ok),
        (b"latency_ms", f_lat),
        (b"region", f_reg),
        (b"service", f_svc),
        (b"trace_id", f_tr),
        (b"payload", f_pay),
        (b"tags", f_tags),
    ])
    .unwrap()
}

fn sample_bundle(n_events: usize, n_quotas: usize) -> ConfigBundle {
    let mut events = Vec::with_capacity(n_events);
    for i in 0..n_events {
        events.push(sample_event(i as i64));
    }
    let mut quotas = std::collections::HashMap::with_capacity(n_quotas);
    for i in 0..n_quotas {
        quotas.insert(format!("tenant_{i:04}"), (i as i64 + 1) * 100);
    }
    ConfigBundle {
        env: "prod".to_string(),
        version: 42,
        events,
        quotas,
    }
}

fn build_strata_bundle(s: &mut StrataStore, b: &ConfigBundle) -> StrataRef {
    let f_env = s.str_bytes(b.env.as_bytes()).unwrap();
    let f_ver = s.int(b.version).unwrap();
    let mut f_events = StrataStore::empty_vec();
    for ev in &b.events {
        let r = build_strata_event(s, ev);
        f_events = s.vec_push(f_events, r).unwrap();
    }
    let mut f_quotas = StrataStore::empty_map();
    for (k, v) in &b.quotas {
        let ks = s.str_bytes(k.as_bytes()).unwrap();
        let vs = s.int(*v).unwrap();
        f_quotas = s.map_set(f_quotas, ks, vs, false).unwrap();
    }
    s.record_new(&[
        (b"env", f_env),
        (b"version", f_ver),
        (b"events", f_events),
        (b"quotas", f_quotas),
    ])
    .unwrap()
}

// ============================================================================
// Benchmarks
// ============================================================================

fn bench_small_rpc() {
    print_section("1. Small Structured RPC Payload (~9 fields + 3 tags)");

    let ev = sample_event(42);
    let json_bytes = serde_json::to_vec(&ev).unwrap();
    let proto_bytes = ev.encode_to_vec();

    let mut s_ev = StrataStore::new();
    let r_ev = build_strata_event(&mut s_ev, &ev);
    s_ev.freeze();
    let strata_bytes = s_ev.export_wire(r_ev).unwrap();

    println!(
        "Wire sizes -> JSON: {} B | Proto3: {} B | STRATA (incl. 64B MAC+Merkle): {} B",
        json_bytes.len(),
        proto_bytes.len(),
        strata_bytes.len()
    );

    report(&bench(
        "Raw    construct TelemetryEvent struct",
        1000,
        120,
        || {
            let v = sample_event(black_box(42));
            black_box(v);
        },
        "native Rust heap fields".to_string(),
    ));
    report(&bench(
        "Raw    clone TelemetryEvent struct",
        1000,
        120,
        || {
            let v = black_box(&ev).clone();
            black_box(v);
        },
        "deep heap clone".to_string(),
    ));
    report(&bench(
        "STRATA build record only (in-memory)",
        500,
        120,
        || {
            let mut st = StrataStore::new();
            let r = build_strata_event(&mut st, black_box(&ev));
            black_box(r);
        },
        "arena alloc, no wire/Merkle".to_string(),
    ));
    report(&bench(
        "JSON   serialize (typed struct)",
        1000,
        150,
        || {
            let v = serde_json::to_vec(black_box(&ev)).unwrap();
            black_box(v);
        },
        format!("{} B", json_bytes.len()),
    ));
    report(&bench(
        "Proto3 encode    (prost struct)",
        1000,
        150,
        || {
            let v = black_box(&ev).encode_to_vec();
            black_box(v);
        },
        format!("{} B", proto_bytes.len()),
    ));
    report(&bench(
        "STRATA build+export_wire (incl. BLAKE3)",
        500,
        150,
        || {
            let mut st = StrataStore::new();
            let r = build_strata_event(&mut st, black_box(&ev));
            let w = st.export_wire(r).unwrap();
            black_box(w);
        },
        format!("{} B", strata_bytes.len()),
    ));
    report(&bench(
        "STRATA export_wire only (from store)",
        500,
        150,
        || {
            let w = s_ev.export_wire(black_box(r_ev)).unwrap();
            black_box(w);
        },
        "canonical clone + 2x BLAKE3".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_mac_only (store)",
        500,
        150,
        || {
            let w = s_ev.export_wire_mac_only(black_box(r_ev)).unwrap();
            black_box(w);
        },
        "canonical clone + 1x frame MAC".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_no_hash (store)",
        500,
        150,
        || {
            let w = s_ev.export_wire_no_hash(black_box(r_ev)).unwrap();
            black_box(w);
        },
        "canonical clone only (no BLAKE3)".to_string(),
    ));

    report(&bench(
        "JSON   deserialize (typed struct)",
        1000,
        150,
        || {
            let v: TelemetryEvent = serde_json::from_slice(black_box(&json_bytes)).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "JSON   deserialize (dynamic Value)",
        1000,
        150,
        || {
            let v: JsonValue = serde_json::from_slice(black_box(&json_bytes)).unwrap();
            black_box(v);
        },
        "self-describing DOM".to_string(),
    ));
    report(&bench(
        "Proto3 decode    (prost struct)",
        1000,
        150,
        || {
            let v = TelemetryEvent::decode(black_box(proto_bytes.as_slice())).unwrap();
            black_box(v);
        },
        "requires schema".to_string(),
    ));
    let budget = default_budget();
    report(&bench(
        "STRATA import_wire (MAC+DAG+Merkle)",
        500,
        150,
        || {
            let v = StrataStore::import_wire(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "self-describing + verified".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_mac_only (small)",
        500,
        150,
        || {
            let v = StrataStore::import_wire_mac_only(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "MAC + DAG check (no Merkle)".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_no_hash (small)",
        500,
        150,
        || {
            let v = StrataStore::import_wire_no_hash(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "DAG check only (no BLAKE3)".to_string(),
    ));

    // Random single-field read on dynamic DOMs
    let json_dom: JsonValue = serde_json::from_slice(&json_bytes).unwrap();
    let (mut dec_st, dec_root, _, _) = StrataStore::import_wire(&strata_bytes, budget).unwrap();
    let _ = &mut dec_st;
    report(&bench(
        "Raw    struct field read (ev.region)",
        10000,
        100,
        || {
            let v = black_box(&ev).region.as_str();
            black_box(v);
        },
        "compile-time struct offset".to_string(),
    ));
    report(&bench(
        "JSON   Value::get(\"region\")",
        5000,
        120,
        || {
            let v = black_box(&json_dom).get("region").unwrap().as_str().unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "STRATA record_get(b\"region\")",
        5000,
        120,
        || {
            let v = dec_st.record_get(black_box(dec_root), b"region").unwrap();
            black_box(v);
        },
        "binary search shape + O(1) slot".to_string(),
    ));
}

fn bench_medium_document() {
    print_section("2. Medium Heterogeneous Document (50 events + 100 quota map)");

    let bundle = sample_bundle(50, 100);
    let json_bytes = serde_json::to_vec(&bundle).unwrap();
    let proto_bytes = bundle.encode_to_vec();

    let mut s_b = StrataStore::new();
    let r_b = build_strata_bundle(&mut s_b, &bundle);
    s_b.freeze();
    let strata_bytes = s_b.export_wire(r_b).unwrap();

    println!(
        "Wire sizes -> JSON: {} B | Proto3: {} B | STRATA: {} B",
        json_bytes.len(),
        proto_bytes.len(),
        strata_bytes.len()
    );

    report(&bench(
        "Raw    construct ConfigBundle struct",
        100,
        150,
        || {
            let b = sample_bundle(black_box(50), black_box(100));
            black_box(b);
        },
        "50 Vec structs + 100 HashMap".to_string(),
    ));
    report(&bench(
        "Raw    clone ConfigBundle struct",
        100,
        150,
        || {
            let b = black_box(&bundle).clone();
            black_box(b);
        },
        "deep heap clone".to_string(),
    ));
    report(&bench(
        "JSON   serialize (bundle)",
        100,
        180,
        || {
            let v = serde_json::to_vec(black_box(&bundle)).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "Proto3 encode    (bundle)",
        100,
        180,
        || {
            let v = black_box(&bundle).encode_to_vec();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "STRATA export_wire (bundle)",
        50,
        180,
        || {
            let w = s_b.export_wire(black_box(r_b)).unwrap();
            black_box(w);
        },
        "incl. canonical HAMT+Merkle".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_mac_only (bundle)",
        50,
        180,
        || {
            let w = s_b.export_wire_mac_only(black_box(r_b)).unwrap();
            black_box(w);
        },
        "canonical clone + frame MAC".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_no_hash (bundle)",
        50,
        180,
        || {
            let w = s_b.export_wire_no_hash(black_box(r_b)).unwrap();
            black_box(w);
        },
        "canonical clone only (no BLAKE3)".to_string(),
    ));

    report(&bench(
        "JSON   deserialize (Value DOM)",
        50,
        180,
        || {
            let v: JsonValue = serde_json::from_slice(black_box(&json_bytes)).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "Proto3 decode    (prost struct)",
        100,
        180,
        || {
            let v = ConfigBundle::decode(black_box(proto_bytes.as_slice())).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    let budget = default_budget();
    let mut dec_words: Vec<u64> = Vec::new();
    let word_cnt = {
        let off = {
            let sym_cnt = u32::from_le_bytes(strata_bytes[8..12].try_into().unwrap()) as usize;
            let mut p = 12usize;
            for _ in 0..sym_cnt {
                let sl = u32::from_le_bytes(strata_bytes[p..p + 4].try_into().unwrap()) as usize;
                p += 4 + sl;
            }
            p
        };
        let wc = u64::from_le_bytes(strata_bytes[off..off + 8].try_into().unwrap()) as usize;
        for i in 0..wc {
            let s = off + 8 + i * 8;
            dec_words.push(u64::from_le_bytes(strata_bytes[s..s + 8].try_into().unwrap()));
        }
        wc
    };
    let _ = word_cnt;
    report(&bench(
        "STRATA validate_wire_dag only (bundle)",
        200,
        150,
        || {
            let st = validate_wire_dag(black_box(&dec_words), budget).unwrap();
            black_box(st);
        },
        "DAG-bomb + cycle check (no hash)".to_string(),
    ));
    report(&bench(
        "STRATA import_wire (bundle)",
        50,
        180,
        || {
            let v = StrataStore::import_wire(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "MAC + DAG + full Merkle".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_mac_only (bundle)",
        50,
        180,
        || {
            let v = StrataStore::import_wire_mac_only(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "MAC + DAG check (trusted Merkle hdr)".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_no_hash (bundle)",
        50,
        180,
        || {
            let v = StrataStore::import_wire_no_hash(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "DAG check only (no BLAKE3)".to_string(),
    ));

    // Lookup in 100-entry map inside document
    let json_dom: JsonValue = serde_json::from_slice(&json_bytes).unwrap();
    let (mut dec_st, dec_root, _, _) = StrataStore::import_wire(&strata_bytes, budget).unwrap();
    let quotas_ref = dec_st.record_get(dec_root, b"quotas").unwrap();
    let q_key = dec_st.str_bytes(b"tenant_0055").unwrap();
    report(&bench(
        "Raw    HashMap::get(\"tenant_0055\")",
        5000,
        120,
        || {
            let v = *black_box(&bundle).quotas.get("tenant_0055").unwrap();
            black_box(v);
        },
        "SipHash std::HashMap".to_string(),
    ));
    report(&bench(
        "JSON   Value map lookup (\"tenant_0055\")",
        5000,
        120,
        || {
            let v = black_box(&json_dom)["quotas"].get("tenant_0055").unwrap().as_i64().unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "STRATA HAMT map_get(\"tenant_0055\")",
        5000,
        120,
        || {
            let v = dec_st.map_get(black_box(quotas_ref), black_box(q_key)).unwrap();
            black_box(dec_st.read_i64(v));
        },
        "XXH32 + 16-way CHAMP".to_string(),
    ));
}

fn bench_large_numeric_array() {
    print_section("3. Large Numeric Vector (5,000 i64s: build, index, wire)");

    let n = 5_000i64;
    let series = MetricSeries {
        name: "cpu_cycles".to_string(),
        values: (0..n).map(|i| i * 13 + 7).collect(),
    };
    let json_bytes = serde_json::to_vec(&series).unwrap();
    let proto_bytes = series.encode_to_vec();

    let mut s = StrataStore::new();
    let mut vec_ref = StrataStore::empty_vec();
    for i in 0..n {
        let v = s.int(i * 13 + 7).unwrap();
        vec_ref = s.vec_push(vec_ref, v).unwrap();
    }
    let name_ref = s.str_bytes(b"cpu_cycles").unwrap();
    let rec_ref = s.record_new(&[(b"name", name_ref), (b"values", vec_ref)]).unwrap();
    s.freeze();
    let strata_bytes = s.export_wire(rec_ref).unwrap();

    println!(
        "Wire sizes -> JSON: {} B | Proto3: {} B | STRATA: {} B",
        json_bytes.len(),
        proto_bytes.len(),
        strata_bytes.len()
    );

    report(&bench(
        "Raw    build 5,000-elem Vec<i64>",
        500,
        150,
        || {
            let mut v = Vec::new();
            for i in 0..n {
                v.push(black_box(i * 13 + 7));
            }
            black_box(v);
        },
        "contiguous heap Vec".to_string(),
    ));
    report(&bench(
        "STRATA build 5,000-elem vec (transient)",
        50,
        180,
        || {
            let mut st = StrataStore::new();
            let mut vr = StrataStore::empty_vec();
            for i in 0..n {
                let v = st.int(i * 13 + 7).unwrap();
                vr = st.vec_push(vr, v).unwrap();
            }
            black_box(vr);
        },
        "16-way trie in-place push".to_string(),
    ));
    report(&bench(
        "STRATA vec_from_slice 5,000-elem vec",
        50,
        180,
        || {
            let mut st = StrataStore::new();
            let elems: Vec<StrataRef> = (0..n).map(|i| st.int(i * 13 + 7).unwrap()).collect();
            let vr = st.vec_from_slice(&elems).unwrap();
            black_box(vr);
        },
        "bottom-up 16-way bulk builder".to_string(),
    ));

    report(&bench(
        "JSON   serialize 5,000 ints",
        100,
        150,
        || {
            let v = serde_json::to_vec(black_box(&series)).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "Proto3 encode    5,000 packed varints",
        100,
        150,
        || {
            let v = black_box(&series).encode_to_vec();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "STRATA export_wire 5,000-elem vec",
        20,
        180,
        || {
            let w = s.export_wire(black_box(rec_ref)).unwrap();
            black_box(w);
        },
        "canonical clone + Merkle + MAC".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_mac_only 5k vec",
        50,
        180,
        || {
            let w = s.export_wire_mac_only(black_box(rec_ref)).unwrap();
            black_box(w);
        },
        "canonical clone + frame MAC".to_string(),
    ));
    report(&bench(
        "STRATA export_wire_no_hash 5k vec",
        50,
        180,
        || {
            let w = s.export_wire_no_hash(black_box(rec_ref)).unwrap();
            black_box(w);
        },
        "canonical clone only (no BLAKE3)".to_string(),
    ));

    report(&bench(
        "JSON   deserialize 5,000 ints (typed)",
        100,
        150,
        || {
            let v: MetricSeries = serde_json::from_slice(black_box(&json_bytes)).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    report(&bench(
        "Proto3 decode    5,000 packed varints",
        100,
        150,
        || {
            let v = MetricSeries::decode(black_box(proto_bytes.as_slice())).unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
    let budget = default_budget();
    report(&bench(
        "STRATA import_wire 5,000-elem vec",
        20,
        180,
        || {
            let v = StrataStore::import_wire(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "MAC + DAG + full Merkle".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_mac_only 5k vec",
        50,
        180,
        || {
            let v = StrataStore::import_wire_mac_only(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "MAC + DAG check (trusted Merkle hdr)".to_string(),
    ));
    report(&bench(
        "STRATA import_wire_no_hash 5k vec",
        50,
        180,
        || {
            let v = StrataStore::import_wire_no_hash(black_box(&strata_bytes), budget).unwrap();
            black_box(v.2);
        },
        "DAG check only (no BLAKE3)".to_string(),
    ));

    let json_dom: JsonValue = serde_json::from_slice(&json_bytes).unwrap();
    report(&bench(
        "Raw    Vec<i64>[3742] index",
        10000,
        100,
        || {
            let v = black_box(&series.values)[3742];
            black_box(v);
        },
        "O(1) pointer offset".to_string(),
    ));
    report(&bench(
        "STRATA vec_get(3742) on 5,000-elem trie",
        5000,
        120,
        || {
            let v = s.vec_get(black_box(vec_ref), 3742).unwrap();
            black_box(s.read_i64(v));
        },
        "depth 3 (3 hops)".to_string(),
    ));
    report(&bench(
        "JSON   Value[\"values\"][3742]",
        5000,
        120,
        || {
            let v = black_box(&json_dom)["values"][3742].as_i64().unwrap();
            black_box(v);
        },
        "".to_string(),
    ));
}

fn bench_updates_transient_vs_cow() {
    print_section("4. Mutation & Snapshots (1,000-key Map & Record updates)");

    let n = 1000usize;
    let mut base_hm: std::collections::HashMap<String, i64> = std::collections::HashMap::with_capacity(n);
    let mut keys_bytes: Vec<Vec<u8>> = Vec::with_capacity(n);
    for i in 0..n {
        let k = format!("k_{i:04}");
        keys_bytes.push(k.as_bytes().to_vec());
        base_hm.insert(k, i as i64);
    }
    let json_base: JsonValue = serde_json::to_value(&base_hm).unwrap();

    let mut raw_hm = base_hm.clone();
    let mut raw_idx = 0usize;
    let raw_keys: Vec<String> = (0..n).map(|i| format!("k_{i:04}")).collect();
    report(&bench(
        "Raw    HashMap::insert (in-place)",
        5000,
        150,
        || {
            let i = raw_idx % n;
            raw_idx += 1;
            raw_hm.insert(raw_keys[i].clone(), (raw_idx as i64) & 0xFFFF);
            black_box(&raw_hm);
        },
        "mutates existing HashMap".to_string(),
    ));
    report(&bench(
        "Raw    HashMap::clone + 1 key update",
        200,
        150,
        || {
            let mut c = black_box(&base_hm).clone();
            c.insert("k_0500".to_string(), 99999);
            black_box(c);
        },
        "full O(N) table+key clone".to_string(),
    ));

    // Build STRATA mutable HAMT
    let mut st_mut = StrataStore::new();
    let mut map_mut = StrataStore::empty_map();
    let mut strata_keys = Vec::with_capacity(n);
    for (i, kb) in keys_bytes.iter().enumerate() {
        let kr = st_mut.str_bytes(kb).unwrap();
        let vr = st_mut.int(i as i64).unwrap();
        strata_keys.push(kr);
        map_mut = st_mut.map_set(map_mut, kr, vr, false).unwrap();
    }
    let words_before = st_mut.arena.len();
    let mut idx = 0usize;
    let r_transient = bench(
        "STRATA transient map_set (in-place)",
        5000,
        150,
        || {
            let i = idx % n;
            idx += 1;
            let v = st_mut.int((idx as i64) & 0xFFFF).unwrap();
            map_mut = st_mut.map_set(map_mut, strata_keys[i], v, false).unwrap();
            black_box(map_mut);
        },
        String::new(),
    );
    let words_after = st_mut.arena.len();
    println!(
        "{:<46} {:>12} {:>10}  arena growth: {} -> {} words",
        r_transient.name,
        fmt_ns(r_transient.ns_per_op()),
        r_transient.iters,
        words_before,
        words_after
    );

    // Frozen CoW snapshots (keep old snapshot intact!)
    st_mut.freeze();
    let frozen_snap = map_mut;
    report(&bench(
        "STRATA frozen map_set (CoW snapshot)",
        2000,
        150,
        || {
            let i = idx % n;
            idx += 1;
            let v = st_mut.int((idx as i64) & 0xFFFF).unwrap();
            let snap2 = st_mut.map_set(frozen_snap, strata_keys[i], v, false).unwrap();
            black_box(snap2);
        },
        "preserves frozen_snap in O(log16 N)".to_string(),
    ));

    // Compare with cloning a 1,000-entry JSON Value / HashMap to keep snapshot!
    report(&bench(
        "JSON   Value::clone + 1 key update",
        100,
        150,
        || {
            let mut c = black_box(&json_base).clone();
            c["k_0500"] = JsonValue::from(99999);
            black_box(c);
        },
        "full O(N) deep clone for snapshot".to_string(),
    ));

    let mut raw_snaps = Vec::with_capacity(100);
    let t_raw0 = Instant::now();
    for k in 0..100usize {
        let mut c = base_hm.clone();
        c.insert(raw_keys[k * 7 % n].clone(), 100_000 + k as i64);
        raw_snaps.push(c);
    }
    let raw_100_ns = t_raw0.elapsed().as_nanos() as f64;
    let _ = raw_snaps;
    println!(
        "{:<46} {:>12} {:>10}  full clone x 100 maps",
        "Raw    100 HashMap snapshots (clone+upd)",
        fmt_ns(raw_100_ns),
        1
    );

    // 100 CoW snapshots of a 1,000-key map: STRATA CoW vs JSON Value::clone
    let snap_base = frozen_snap;
    let mut snap_store = StrataStore::new();
    let mut snap_map = StrataStore::empty_map();
    let mut snap_keys = Vec::with_capacity(n);
    for (i, kb) in keys_bytes.iter().enumerate() {
        let kr = snap_store.str_bytes(kb).unwrap();
        let vr = snap_store.int(i as i64).unwrap();
        snap_keys.push(kr);
        snap_map = snap_store.map_set(snap_map, kr, vr, false).unwrap();
    }
    snap_store.freeze();
    let base_words = snap_store.arena.len();
    let mut snaps = Vec::with_capacity(100);
    let t0 = Instant::now();
    for k in 0..100usize {
        let v = snap_store.int(100_000 + k as i64).unwrap();
        let s_k = snap_store.map_set(snap_map, snap_keys[k * 7 % n], v, false).unwrap();
        snaps.push(s_k);
    }
    let cow_100_ns = t0.elapsed().as_nanos() as f64;
    let cow_delta_bytes = (snap_store.arena.len() - base_words) * 8;
    let _ = (snap_base, snaps);
    println!(
        "{:<46} {:>12} {:>10}  +{} B total (+{} B/snap) for 100 snaps",
        "STRATA 100 CoW snapshots (1,000-key map)",
        fmt_ns(cow_100_ns),
        1,
        cow_delta_bytes,
        cow_delta_bytes / 100
    );

    // Proto3 clone + update + encode baseline for Section 4
    let mut proto_map_msg = sample_bundle(0, 1000);
    report(&bench(
        "Proto3 clone + 1-key update + encode",
        100,
        150,
        || {
            let mut c = black_box(&proto_map_msg).clone();
            c.quotas.insert("tenant_0500".to_string(), 99999);
            let b = c.encode_to_vec();
            black_box(b);
        },
        "1,000-entry map snapshot + wire".to_string(),
    ));
    let _ = &mut proto_map_msg;

    // Record O(1) slot update vs Raw struct mutation/clone
    let mut raw_ev = sample_event(42);
    report(&bench(
        "Raw    struct field write (raw_ev.id = x)",
        10000,
        100,
        || {
            raw_ev.id = black_box(42);
            black_box(&raw_ev);
        },
        "in-place field write".to_string(),
    ));
    report(&bench(
        "Raw    struct clone + 1 field write",
        1000,
        120,
        || {
            let mut c = black_box(&raw_ev).clone();
            c.id = 99;
            black_box(c);
        },
        "deep heap clone of Strings/Vec".to_string(),
    ));

    // Record O(1) slot update vs JSON object update
    let mut st_rec = StrataStore::new();
    let f0 = st_rec.int(1).unwrap();
    let f1 = st_rec.int(2).unwrap();
    let f2 = st_rec.str_bytes(b"active").unwrap();
    let f3 = StrataStore::f64(3.14);
    let mut rec_mut = st_rec
        .record_new(&[(b"a", f0), (b"b", f1), (b"status", f2), (b"score", f3)])
        .unwrap();
    report(&bench(
        "STRATA transient record_set (in-place)",
        5000,
        120,
        || {
            let v = st_rec.int(42).unwrap();
            rec_mut = st_rec.record_set(rec_mut, b"b", v).unwrap();
            black_box(rec_mut);
        },
        "0 arena allocs".to_string(),
    ));
    st_rec.freeze();
    let rec_frozen = rec_mut;
    report(&bench(
        "STRATA frozen record_set (CoW)",
        5000,
        120,
        || {
            let v = st_rec.int(99).unwrap();
            let r2 = st_rec.record_set(rec_frozen, b"b", v).unwrap();
            black_box(r2);
        },
        "O(1) 6-word CoW, shares Shape".to_string(),
    ));
}

fn bench_slice_and_merkle_and_security() {
    print_section("5. O(1) SliceView, Incremental Merkle Hashing & DAG-Bomb Defense");

    // 10,000-element vector slice
    let n = 10_000i64;
    let mut s = StrataStore::new();
    let mut big_vec = StrataStore::empty_vec();
    for i in 0..n {
        let v = s.int(i).unwrap();
        big_vec = s.vec_push(big_vec, v).unwrap();
    }
    s.freeze();
    let std_vec: Vec<i64> = (0..n).collect();

    report(&bench(
        "Raw    &[i64] slice borrow [2500..3500]",
        10000,
        100,
        || {
            let sub = &black_box(&std_vec)[2500..3500];
            black_box(sub);
        },
        "O(1) borrowed fat pointer".to_string(),
    ));
    report(&bench(
        "Raw    Vec::to_vec copy [2500..3500]",
        2000,
        120,
        || {
            let sub = black_box(&std_vec)[2500..3500].to_vec();
            black_box(sub);
        },
        "O(K) heap memcpy (8 KB)".to_string(),
    ));
    report(&bench(
        "STRATA slice(big_vec, 2500, 1000)",
        5000,
        120,
        || {
            let sv = s.slice(black_box(big_vec), 2500, 1000).unwrap();
            black_box(sv);
        },
        "O(1) 3-word SliceView".to_string(),
    ));
    report(&bench(
        "JSON   copy+serialize 1,000-elem slice",
        500,
        120,
        || {
            let sub = black_box(&std_vec)[2500..3500].to_vec();
            let b = serde_json::to_vec(&sub).unwrap();
            black_box(b);
        },
        "O(K) copy + format".to_string(),
    ));

    // Incremental Merkle hashing on a 256-entry frozen map after 1-key CoW update!
    let mut ms = StrataStore::new();
    let mut m = StrataStore::empty_map();
    let mut mkeys = Vec::with_capacity(256);
    for i in 0..256i64 {
        let k = ms.str_bytes(format!("item_{i:03}").as_bytes()).unwrap();
        let v = ms.int(i * 17).unwrap();
        mkeys.push(k);
        m = ms.map_set(m, k, v, false).unwrap();
    }
    ms.freeze();
    // Prime MerkleCache
    let _ = ms.merkle_hash(m).unwrap();
    let cached_entries = ms.merkle_cache.len();

    // JSON canonicalize + BLAKE3 baseline (re-serialize 256-entry map + hash)
    let mut jmap = serde_json::Map::new();
    for i in 0..256i64 {
        jmap.insert(format!("item_{i:03}"), JsonValue::from(i * 17));
    }
    let jval = JsonValue::Object(jmap);

    report(&bench(
        "JSON   serialize + BLAKE3 (256-key map)",
        200,
        150,
        || {
            let bytes = serde_json::to_vec(black_box(&jval)).unwrap();
            let d = blake3_hash(&bytes);
            black_box(d);
        },
        "BTreeMap sorted + full re-hash".to_string(),
    ));

    let mut cold_s = StrataStore::new();
    let mut cold_m = StrataStore::empty_map();
    for i in 0..256i64 {
        let k = cold_s.str_bytes(format!("item_{i:03}").as_bytes()).unwrap();
        let v = cold_s.int(i * 17).unwrap();
        cold_m = cold_s.map_set(cold_m, k, v, false).unwrap();
    }
    report(&bench(
        "STRATA cold merkle_hash (256-key map)",
        50,
        150,
        || {
            cold_s.merkle_cache.clear();
            let d = cold_s.merkle_hash(black_box(cold_m)).unwrap();
            black_box(d);
        },
        "full HAMT traversal + sort".to_string(),
    ));

    let v_new = ms.int(999_999).unwrap();
    let m_updated = ms.map_set(m, mkeys[128], v_new, false).unwrap();
    ms.freeze();
    let base_cache = ms.merkle_cache.clone();
    report(&bench(
        "STRATA incremental merkle (1-key CoW)",
        500,
        150,
        || {
            ms.merkle_cache = base_cache.clone();
            let d = ms.merkle_hash(black_box(m_updated)).unwrap();
            black_box(d);
        },
        format!("reuses {cached_entries} cached subtrees"),
    ));

    // Hierarchical MerkleCache: 50-event ConfigBundle with 1-event CoW edit (skips 49/50 subtrees!)
    let bundle = sample_bundle(50, 100);
    let mut bs = StrataStore::new();
    let br = build_strata_bundle(&mut bs, &bundle);
    bs.freeze();
    let _ = bs.merkle_hash(br).unwrap();
    let b_cache = bs.merkle_cache.clone();
    let evs_ref = bs.record_get(br, b"events").unwrap();
    let ev0_ref = bs.vec_get(evs_ref, 25).unwrap();
    let new_lat = StrataStore::f64(999.5);
    let ev0_upd = bs.record_set(ev0_ref, b"latency_ms", new_lat).unwrap();
    // Rebuild vec with ev0_upd at slot 25? Or update a 50-event map:
    let mut hmap = StrataStore::empty_map();
    let mut hkeys = Vec::with_capacity(50);
    for i in 0..50usize {
        let k = bs.str_bytes(format!("ev_{i:02}").as_bytes()).unwrap();
        let evr = build_strata_event(&mut bs, &bundle.events[i]);
        hkeys.push(k);
        hmap = bs.map_set(hmap, k, evr, false).unwrap();
    }
    bs.freeze();
    let _ = bs.merkle_hash(hmap).unwrap();
    let h_cache = bs.merkle_cache.clone();
    let h_upd_rec = bs.record_set(ev0_ref, b"latency_ms", new_lat).unwrap();
    let hmap_upd = bs.map_set(hmap, hkeys[25], h_upd_rec, false).unwrap();
    bs.freeze();
    let j_bundle_bytes = serde_json::to_vec(&bundle).unwrap();
    let _ = b_cache;
    let _ = ev0_upd;
    report(&bench(
        "JSON   serialize+BLAKE3 (50-event map)",
        100,
        150,
        || {
            let b = serde_json::to_vec(black_box(&bundle)).unwrap();
            let d = blake3_hash(&b);
            black_box(d);
        },
        format!("{} B full re-hash", j_bundle_bytes.len()),
    ));
    report(&bench(
        "STRATA cold merkle (50-event map)",
        20,
        150,
        || {
            bs.merkle_cache = empty_merkle_cache();
            let d = bs.merkle_hash(black_box(hmap_upd)).unwrap();
            black_box(d);
        },
        "all 50 event subtrees hashed".to_string(),
    ));
    report(&bench(
        "STRATA incr merkle (50-event, 1 edit)",
        100,
        150,
        || {
            bs.merkle_cache = h_cache.clone();
            let d = bs.merkle_hash(black_box(hmap_upd)).unwrap();
            black_box(d);
        },
        "skips 49/50 frozen event subtrees".to_string(),
    ));

    // Anti-DAG-bomb linear check speed
    let mut bomb_words: Vec<u64> = Vec::new();
    bomb_words.push(strata::node::pack_header(strata::val64::KIND_VEC, 0, 2));
    bomb_words.push(strata::val64::encode_i48(1).raw);
    bomb_words.push(strata::val64::encode_i48(2).raw);
    let mut prev = 0usize;
    for _ in 0..22 {
        let cur = bomb_words.len();
        bomb_words.push(strata::node::pack_header(strata::val64::KIND_VEC, 0, 2));
        bomb_words.push(
            strata::node::make_rel_ref(strata::val64::KIND_VEC, cur + 1, prev)
                .unwrap()
                .raw,
        );
        bomb_words.push(
            strata::node::make_rel_ref(strata::val64::KIND_VEC, cur + 2, prev)
                .unwrap()
                .raw,
        );
        prev = cur;
    }
    let rs = bomb_words.len();
    bomb_words.push(
        strata::node::make_rel_ref(strata::val64::KIND_VEC, rs, prev)
            .unwrap()
            .raw,
    );
    let budget = default_budget();
    report(&bench(
        "STRATA reject 2^22 DAG bomb (validate)",
        5000,
        120,
        || {
            let err = validate_wire_dag(black_box(&bomb_words), budget).unwrap_err();
            debug_assert_eq!(err, WireError::DagBombRejected);
            black_box(err);
        },
        "4.19M virtual nodes in 70 words".to_string(),
    ));
}

fn main() {
    println!("STRATA vs Raw Rust Structs vs JSON (serde_json) vs Proto3 (prost) Benchmark Suite");
    println!("Release build (opt-level = 3, LTO = thin)");

    bench_small_rpc();
    bench_medium_document();
    bench_large_numeric_array();
    bench_updates_transient_vs_cow();
    bench_slice_and_merkle_and_security();
    println!();
}
