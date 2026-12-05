# SLATE

**SLATE** is an embedded, formally verified (Verus + Rust), TigerBeetle-inspired database engine and Datalevin-style Datalog + Pull query engine built natively on top of [`strata`](../strata).

## Architecture

SLATE unifies three complementary systems ideas:
1. **STRATA (`Val64` + Arena + BLAKE3 Merkle DAG)** — Every attribute value is stored as an 8-byte `Val64` handle inside a frozen persistent `StrataStore` arena, eliminating row/JSON/CBOR deserialization on reads, queries, and wire transport.
2. **Datalevin-Style EAV / AVE / VAE Triple Indices & Datalog** — Three sorted SoA LSM-Tree grooves (`EavGroove`, `AveGroove`, `VaeGroove`) indexed with a 16-byte big-endian `CollationKey16` total order + exact STRATA Arena tie-breaking, a cost-based query planner with predicate push-down (including string prefix scans), stratified semi-naive fixpoint recursive Datalog rules, and STRATA-native `PullSpec` (`KIND_RECORD`s sharing interned `Shape`s).
3. **TigerBeetle-Style Storage Discipline** — Fixed 4KB cache-line-aligned SoA blocks protected by BLAKE3-256 checksums, alternating dual-slot hash-chained superblocks (`Slot 0` / `Slot 1`), deterministic fault-injection simulation (`FaultySimStorage`), batch-oriented `sync()`, and cryptographic `retract_secure` / `compact_scrub` zero-wiping.

## Modules

- `src/collation.rs` — Verus-verified `CollationKey16` total order + exact STRATA Arena tie-breaking.
- `src/block.rs` — Verus-verified 4KB SoA blocks (`EavBlock`, `AveBlock`, `VaeBlock`) with BLAKE3 checksums & binary search.
- `src/storage.rs` — Verus-verified dual-slot hash-chained `Superblock` + `Send + Sync` `Storage` trait (`MemStorage`, `FileStorage`, `FaultySimStorage`).
- `src/wal.rs` & `src/group_commit.rs` — Write-ahead log ring with BLAKE3 chain hashing, checkpoint recycling, and TigerBeetle-style concurrent group commit (`GroupCommitter`).
- `src/schema.rs` — `AttrSchema` (`ValueType`, `Cardinality`, `UniqueMode`, `noindex`, `is_ref`) + `SchemaRegistry`.
- `src/lsm.rs` — 3-level (`L0`/`L1`/`L2`) SoA LSM-tree grooves (`EavGroove`, `AveGroove`, `VaeGroove`), 64KB extent Bloom filters, `BlockCache`, and `Manifest`.
- `src/roaring.rs` — Verus-verified Roaring bitmap containers (sorted array, 8KB dense bitset, RLE runs) for low-cardinality attribute intersections.
- `src/column.rs` — Verus-verified columnar codecs (Frame-of-Reference bitpacking, Dictionary, RLE) + Value Zone-Maps (`min_i64`/`max_i64`) + `WideGroup` hot-attribute storage.
- `src/sketch.rs` — Verus-verified `HyperLogLog64` + 16-bucket `EquiDepthHist` + `AttrSketch` persisted in `Manifest` (`SLSKH1`).
- `src/arena_log.rs` — Persistent `StrataStore` checkpointing, cross-store `Val64` import/export, and reachability-based `vacuum_store_and_scrub`.
- `src/db.rs` — `SlateDb<S>`, lock-free `SlateSnapshot` MVCC views, `flush_and_commit`, `compact_columnar`, `drop_older_than`, `build_sketches`, `compact_scrub`, `verify_all_checksums`.
- `src/tx.rs` — `TxBuilder`, `TypedTxBatch` zero-alloc typed ingest, `:db/unique` (`Identity` upsert / `Value` conflict), `:db/cardinality :one` auto-retraction, `retract_secure`, and zero-copy `transact_strata`.
- `src/planner.rs` — Sketch-backed (`HLL` + `EquiDepthHist`) cost-based query planner with predicate push-down to `AveRange` / Roaring / Columnar Zone-Maps.
- `src/wcoj.rs` — Worst-Case Optimal Join (Leapfrog Triejoin over 1/2-level sorted tries with galloping seek) for cyclic 2-core queries.
- `src/rules.rs` — Stratified semi-naive fixpoint recursive Datalog rule engine.
- `src/query_ast.rs` & `src/query.rs` — Rust Datalog AST, `PreparedQuery`, `QueryScratch`, morsel-parallel joins, `or`/`or-join`/`not`/`not-join`, aggregates, sorting/pagination, outputting native `(StrataStore, StrataRef)`.
- `src/pull.rs` — STRATA-native `PullSpec` (`pull`, `pull_many`) returning `KIND_RECORD`s sharing interned `Shape`s.

See [`OPTIMIZATION_PLAN.md`](OPTIMIZATION_PLAN.md) for the multi-workload roadmap (M1–M6 completed).

## Verification & Benchmarks

Verified with `cargo verus verify`:
- **`strata`**: **547 verified, 0 errors** (zero `assume`/`admit`; `external_body` restricted to SIMD BLAKE3 wrappers, `f64` bitcasts, and OS clock).
- **`slate`**: **327 verified, 0 errors** (zero `assume`/`admit`/`external_body`).
- **Tests**: `cargo test` passes **12/12** integration tests + **3/3** deterministic simulation & differential fuzz tests (`sim_fuzz_tests.rs`).

Measured in `--release` (`LTO = thin`) on `datalevin_bench` (20k entities / 100k datoms) and `write_bench` (16 concurrent writers):

| Benchmark | Result |
|---|---|
| `TypedTxBatch` ingest (20k entities / 100k datoms) | **59.4–108.8 ms** |
| Concurrent group-commit (`write_bench`, `gc-typed-16t`) | **244.7k rec/sec** |
| `q1` / `q3-roaring` / `q4-roaring` (20k entities) | **0.22 ms** / **0.24–0.29 ms** / **0.55–0.62 ms** |
| `q5` 4-clause join (20k hits) / `wcoj-triangle` (40 hits) | **10.7 ms** / **0.30 ms** |
| Columnar compression (`:age`, `:sex`) & Zone-Map scan | **8.5x / 8.0x** (`0.27 ms` scan) |
| `PullMany` 1,000 entities (interned `Shape`) | **779 µs** |
| Full `compact_scrub()` + Arena vacuum + page wipe | **10.9 ms** |

From `slate/`:

```bash
source "$HOME/.cargo/env"
# Full Cargo + Verus verification:
cargo verus verify
# Integration + deterministic crash/differential fuzz tests:
cargo test
# Release benchmarks (LTO = thin):
cargo run --release --manifest-path bench/Cargo.toml --bin datalevin_bench
cargo run --release --manifest-path bench/Cargo.toml --bin write_bench
```
