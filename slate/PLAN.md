# SLATE Implementation Plan

**SLATE** is a formally verified, single-node embedded database format and Datalog query engine built natively on `strata`, combining Datalevin's fact-first EAV/AVE/VAE Datalog architecture with TigerBeetle's high-throughput LSM-Forest, SoA cache-line blocks, zero-allocation steady-state execution, and deterministic simulation testing.

> Scope: Rust APIs only in v1 (no Clojure/EDN string parser). v2 extensions (sub-document path indexing, full-text BM25, HNSW/SIMD vector similarity, `io_uring`) build cleanly on v1's modular seams.

---

## Core Architecture

1. **Fact-First EAV Model over Native STRATA `Val64`**
   - Datoms `(e: u64, a: u32 (SymbolId), v: Val64)` store immediates (`Nil`, `Bool`, `I48`, `F64`, `<=6B InlineStr/InlineBin`, `EmptyVec`, `EmptyMap`) inline in 8 bytes.
   - Heap values (`Str`, `Bin`, `Record`, `Vec`, `Map`, `Set`, `Variant`, `Dec128`, `BigInt`) live in a persistent CoW `StrataStore` `Arena` + `SymbolTable` + `ShapeCache`.
   - Retractions physically delete facts (using tombstones across LSM levels and physical reclamation during compaction), with optional cryptographic `secure_scrub` zeroing.

2. **TigerBeetle-Inspired LSM-Forest of Specialized "Grooves" + SoA Blocks**
   - Separate sorted indexes (`EavGroove`, `AveGroove`, `VaeGroove`) packed in fixed-size **Structure-of-Arrays (SoA) 4 KB / 16 KB blocks** (`[u64; N]`, `[u32; N]`, `[Val64; N]`, `[u8; N]`) so binary search and range filters touch only key cache lines with zero deserialization on read.
   - **Batched Ingestion & Incremental Compaction**: Writes accumulate in a sorted mutable batch (`transact_batch` / `transact_strata`) -> frozen immutable table -> leveled sorted blocks, with one sequential durable sync per transaction batch.
   - **Manifest Fence Keys & Cardinality Counts**: Every table/block tracks `(min_key, max_key, live_count)` in the Manifest so the cost-based Datalog optimizer gets fast $O(1)$–$O(\log N)$ cardinality estimates without random B+Tree write amplification.

3. **Deep BLAKE3 Integrity & Dual Superblock Durability**
   - Dual-slot superblocks with hash-chained commit headers (`prev_commit_hash`) and per-block `simd-blake3` checksums behind a sans-IO `Storage` trait (`MemStorage`, `FileStorage`, `FaultySimStorage`).

4. **Zero-Copy STRATA Input/Output**
   - Input: `transact_strata(&mut db, &store, root_ref)` reads `KIND_RECORD` / `KIND_VEC` directly via `Shape` field symbol IDs.
   - Output: `q` returns `StrataStore` + `StrataRef` (`KIND_VEC` of tuple `KIND_VEC`s) using reusable `QueryScratch`; `pull` / `pull_many` emit `KIND_RECORD`s sharing interned `Shape`s across entities, ready for `export_wire*` or `merkle_hash`.

---

## Phased Implementation Plan

### Phase 1: Core Data Model, Canonical Collation & Verified Storage Primitives
- **`src/collation.rs` (Verus-verified)**:
  - Canonical total-order encoding for `Val64` (`Nil < Bool < Number(I48/I64/U64/F64/Dec128/BigInt) < Str < Bin < Vec < Map < Record`) preserving cross-numeric order (e.g., `I48(-5) < F64(1.5) < I64(10^15)`).
  - Compact 16-byte fixed collation prefix (`CollationKey16`) for fast in-block SoA comparison + exact fallback comparison via `Arena`.
- **`src/block.rs` (Verus-verified)**:
  - Zero-deserialization SoA sorted blocks (`EavBlock`, `AveBlock`, `VaeBlock`), binary search / `lower_bound` / range slice iterators, and BLAKE3 block checksums.
- **`src/storage.rs`**:
  - Sans-IO `Storage` trait (`read_block`, `write_block`, `sync`, `file_len`), `MemStorage`, `FileStorage` (dual-slot superblock + hash-chained commits), and `FaultySimStorage` (seeded crash / torn-write / bit-rot fault injection).

### Phase 2: LSM-Forest Grooves, Persistent STRATA Arena & MVCC Snapshots
- **`src/lsm.rs`**:
  - `EavGroove`, `AveGroove` (respecting `:db/noindex`, `:db/unique`, `:db/cardinality`), and `VaeGroove` (reverse `EntityRef` index).
  - Sorted `MutableTable` -> `ImmutableTable` -> leveled SST blocks, Manifest with min/max fences + live counts, incremental compaction with tombstone dropping, and O(1) immutable `Snapshot` handles.
- **`src/arena_log.rs`**:
  - Persistent `StrataStore` value arena + `SymbolTable` + `ShapeCache` checkpointed alongside superblock commits.
  - `retract_secure` & `compact_scrub` cryptographically zeroing retracted datoms, obsolete blocks, and unreachable arena words.

### Phase 3: Rust Transact, Cost-Based Planner, Datalog & Pull Engine
- **`src/tx.rs`**:
  - Fluent Rust `TxBuilder` (`assert`, `retract`, `retract_entity`, `retract_secure`, entity tempids, `:db/unique :identity | :value` upsert/conflict checks, `:db/cardinality :one | :many`).
  - Zero-copy `transact_strata` ingesting `KIND_RECORD` / `KIND_VEC` directly from `strata::StrataStore`.
- **`src/planner.rs`**:
  - Cost-based query planner using Manifest `(min, max, count)` statistics for join ordering, index selection (`EAV` vs `AVE` vs `VAE`), and range predicate push-down (`>=`, `>`, `<=`, `<`, prefix).
- **`src/query.rs` & `src/rules.rs`**:
  - Typed Rust Datalog API (`Query`, `PreparedQuery`) supporting `:find` (`Rel`, `Coll`, `Tuple`, `Scalar`), aggregates (`count`, `sum`, `min`, `max`, `avg`, `distinct`), `:in` bindings (including `StrataRef`s), joins, `or`/`not`/`not-join`, predicates, `:order-by`, `:limit`, `:offset`, and `QueryScratch` buffer reuse.
  - Stratified semi-naive fixpoint engine for recursive rules (graph reachability, transitive closure).
- **`src/pull.rs`**:
  - `pull` / `pull_many` returning STRATA `KIND_RECORD`s sharing interned `Shape`s across entities (`*`, nested forward/reverse refs, defaults, limits).

### Phase 4: Formal Proofs, VOPR Simulator, Tests & Benchmarks
- **Verus proofs**: Zero `assume`/`admit`, verifying `collation` ordering invariants, SoA block binary search & bounds, merge-sort invariants, superblock commit slot selection, and `secure_scrub` zeroing.
- **VOPR Simulator + Integration Tests**: Seeded `FaultySimStorage` crash/torn-write/bit-rot tests + end-to-end Rust Datalog, recursive rules, `Pull`, `transact_strata`, MVCC snapshots, and `retract_secure` tests.
- **Benchmarks (`slate/bench`)**: Measure batch ingest, point/range Datalog queries, recursive graph closure, `pull` -> `STRATA01` wire export, and compaction overhead against `HashMap`/`BTreeMap` and raw `strata` baselines in `--release`.

---

## v2 Roadmap (Post-v1)
- Sub-document path indexing for nested STRATA `KIND_RECORD`/`KIND_MAP`/`KIND_VEC` values (`idoc`-style)
- BM25 full-text inverted index integrated into Datalog `:where` clauses
- HNSW / SIMD vector similarity index over STRATA numeric vectors
- Linux `io_uring` `Storage` backend for batched async reads/writes
