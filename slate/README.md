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
- `src/storage.rs` — Verus-verified dual-slot hash-chained `Superblock` + `Storage` trait (`MemStorage`, `FileStorage`, `FaultySimStorage`).
- `src/schema.rs` — `AttrSchema` (`ValueType`, `Cardinality`, `UniqueMode`, `noindex`, `is_ref`) + `SchemaRegistry`.
- `src/lsm.rs` — 3-level (`L0`/`L1`/`L2`) SoA LSM-tree grooves (`EavGroove`, `AveGroove`, `VaeGroove`), `BlockCache`, and `Manifest`.
- `src/arena_log.rs` — Persistent `StrataStore` checkpointing, cross-store `Val64` import/export, and reachability-based `vacuum_store_and_scrub`.
- `src/db.rs` — `SlateDb<S>`, lock-free `SlateSnapshot` MVCC views, `flush_and_commit`, `compact_scrub`, `verify_all_checksums`.
- `src/tx.rs` — `TxBuilder`, `:db/unique` (`Identity` upsert / `Value` conflict), `:db/cardinality :one` auto-retraction, `retract_secure`, and zero-copy `transact_strata`.
- `src/planner.rs` — Cost-based query planner using `Manifest` statistics + predicate push-down to `AveRange`.
- `src/rules.rs` — Stratified semi-naive fixpoint recursive Datalog rule engine.
- `src/query_ast.rs` & `src/query.rs` — Rust Datalog AST, `PreparedQuery`, `QueryScratch`, joins, `or`/`or-join`/`not`/`not-join`, aggregates, sorting/pagination, outputting native `(StrataStore, StrataRef)`.
- `src/pull.rs` — STRATA-native `PullSpec` (`pull`, `pull_many`) returning `KIND_RECORD`s sharing interned `Shape`s.

See [`OPTIMIZATION_PLAN.md`](OPTIMIZATION_PLAN.md) for the multi-workload roadmap covering OLTP (TigerBeetle-class), time series (TimescaleDB-class), analytics (DuckDB-class), and out-of-line CAS blob storage (S3/GCS-class).

## Verification & Benchmarks

Verified with `cargo verus verify` (**125 verified, 0 errors** in `slate`, **0 `assume`/`admit`/`external_body`**) and `cargo test` (**6/6 integration tests passed**).

Measured with `cargo run --release --manifest-path bench/Cargo.toml` (`LTO = thin`):

| Benchmark | Result |
|---|---|
| `TxBuilder` ingest (10k entities / 30k datoms) | **24.9 ms** (**1.20M datoms/sec**) |
| Zero-copy `transact_strata` (30k datoms) | **18.9 ms** (**1.59M datoms/sec**) |
| `PreparedQuery` AVE range push-down + join (100 hits) | **86.2 µs/query** |
| `PullMany` 1,000 entities (interned `Shape`) | **779 µs** |
| Full `compact_scrub()` + Arena vacuum + page wipe | **10.9 ms** |

From `slate/`:

```bash
source "$HOME/.cargo/env"
# Fast pure-Rust Verus verification (zero axioms/admits):
verus --crate-type=lib src/lib.rs --triggers-mode silent
# Full Cargo + Verus verification:
cargo verus verify
# Integration tests (transactions, Datalog, rules, pull, MVCC, secure scrub, FaultySimStorage):
cargo test
# Release benchmarks (LTO = thin):
cargo run --release --manifest-path bench/Cargo.toml
```
