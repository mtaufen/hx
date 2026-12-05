# SLATE Performance Optimization Plan (OLTP, Time Series, OLAP, Blob Storage)

This document outlines the optimization roadmap for pushing **SLATE** as close as possible to hardware and algorithmic performance limits across **transaction processing (TigerBeetle-class)**, **time series (TimescaleDB-class)**, **analytics (DuckDB-class)**, and **blob/filesystem storage (S3/GCS-class)** — while preserving the **datom model (`E, A, V, op`)**, **Datalog query semantics**, and **Verus formal verification** as the unifying foundation.

> **Core Architectural Principle:** Preserve the logical datom + Datalog contract at the API and planner boundary while specializing the physical storage layouts and execution engine underneath. Today, SLATE stores every datom the exact same way (`BTreeMap` memtables → 4 KB uncompressed EAV/AVE/VAE blocks → in-memory `StrataArena`) and executes queries row-by-row (`Vec<Vec<u64>>`). Removing those uniform bottlenecks unlocks 5×–50×+ gains across all four workloads without sacrificing Datalog expressiveness or ACID/Verus guarantees.

---

## Current Baseline (Post-WAL Commit `cbc46ef`)

Measured on `/tmp` (`/dev/vda`) with `FileStorage` + `fdatasync`:
- `pure-write batch=1`: **1,757.3 rec/s** (`1,757.3 tx/s`, `p50=257 µs`, `1.30 MB`)
- `pure-write batch=10`: **20,579.0 rec/s** (`2,057.9 tx/s`, `p50=278 µs`, `3.61 MB`)
- `pure-write batch=100`: **92,731.7 rec/s** (`927.3 tx/s`, `~371k datoms/s`, `p50=729 µs`, `6.23 MB`)
- `pure-write batch=1000`: **85,925.5 rec/s** (`85.9 tx/s`, `p50=4.88 ms`, `p99=126.5 ms`, `33.41 MB`)
- `mixed-50/50`: **1,625–2,542 pairs/s** (`17.02 MB`)
- In-memory Datalog (20k entities / 100k datoms): `add-all` **78.8 ms**, `q1` **0.50–0.62 ms**, `q5` (5-way join) **194–405 ms**

---

## Summary: Priority Roadmap & Metric Impact

| Phase | Change | Primary Metrics Improved | Estimated Target vs Current SLATE |
|---|---|---|---|
| **P1** | **Group commit + 64–256 MiB WAL + async background checkpoint/compaction** | `tx/s`, `p99` write latency | `tx/s`: **1.7k → 30k–100k** (concurrent); `p99`: **126 ms → <2 ms** |
| **P2** | **Vectorized `ColumnarBatch` engine + zero-copy `BlockCache` cursors + late materialization** | Analytical read latency (`q5`, aggs), point-read CPU | OLAP scans/joins: **5×–20× faster** |
| **P3** | **Flat batch-sorted write buffer + typed fast path + 64–256 KB extent blocks + `noindex` tuning** | `rec/s`, `datoms/s`, write amplification | `rec/s`: **93k → 300k–600k**; `datoms/s`: **371k → 1.5M–2.5M** |
| **P4** | **Time-chunked LSM + columnar delta/Gorilla compression + zone maps/Roaring bitmaps** | Time-series ingest/scan, disk footprint, retention | Disk size: **5×–15× smaller**; range scans/drops: **10×–100× faster** |
| **P5** | **WCOJ (Leapfrog) + morsel-driven multi-core query execution + lock-free page cache** | Complex Datalog joins & multi-core throughput | Scales linearly across cores; eliminates join blowups |
| **P6** | **Out-of-line CAS `BlobRef` extent store + streaming range I/O + long-prefix key index** | Blob throughput (`GB/s`), RAM boundedness | Streams at disk/NIC wire speed; **zero `StrataArena` bloat** |

---

## Detailed Bottlenecks, Rationale & Optimization Steps by Workload

### 1. OLTP & High-Throughput Writes (`tx/s`, `rec/s`, `datoms/s`, `p99`)

#### Why SLATE Is Currently Bounded Here
1. **Single-writer synchronous `fdatasync` per `transact()` (`tx/s` = `1,757/s`)**: Every `transact()` pays a full `pwrite` + `fdatasync` (~257 µs median on `/dev/vda`), capping unbatched single-writer throughput at `~1 / fsync_latency`.
2. **Fixed 1 MiB WAL (`WAL_PAGES = 256`) + synchronous checkpoints (`p99 = 126.5 ms`)**: At `batch=1000`, the 1 MiB WAL ring fills every ~4–5 transactions and blocks the writer thread to run `flush_and_commit()` and L0→L1→L2 compaction synchronously, creating large `p99` tail-latency spikes and extra disk churn.
3. **3× `BTreeMap` insertions + heap allocations per datom (`rec/s` = `92.7k`, `datoms/s` = `371k`)**: Every single datom currently allocates/inserts into `EavGroove.mem`, `AveGroove.mem`, and `VaeGroove.mem`, constructs a `CollationKey16`, and allocates/clones `EavEntry` / `AveEntry` / `VaeEntry` vectors—causing $O(\log N)$ pointer-chasing per datom.
4. **Dynamic string/attr resolution + `StrataArena` overhead**: Inside the critical write path (`tx.rs`), `TxVal` converts through `StrataRef` → `import_val_to_db` → `val64_to_key16` → `HashMap` symbol lookups for every datom.
5. **Small 4 KB blocks (`CAP_EAV = 192`, `CAP_AVE = 108`)**: Computing BLAKE3 + headers every 4 KB wastes ~12% on metadata/checksums and limits sequential compaction throughput.

#### Optimization Steps & Rationale
1. **Group Commit + `io_uring` WAL Pipeline (P1) → *Target: 30k–100k+ concurrent `tx/s`, <2 ms `p99`***
   - Coalesce multiple concurrent callers' pending WAL frames into one contiguous `io_uring` write + `IORING_OP_FSYNC` (or dedicated WAL flusher thread), acknowledging all writers in the group together so `fdatasync` latency is amortized across concurrent independent writers—not just within a single caller's batch.
   - Pre-allocate a large WAL ring (e.g., **64–256 MiB** via `fallocate` so `fdatasync` never has to flush inode size metadata) and move checkpoints + L0→L1→L2 compaction to a **background worker thread** operating on frozen immutable snapshots. This removes `126 ms` `p99` stalls from the commit path completely.
2. **Flat / Arena-Backed Write Buffers & Typed Fast Path (P3) → *Target: 300k–600k `rec/s`, 1.2M–2.5M `datoms/s`***
   - Replace per-datom `BTreeMap` insertions in `mem` with an **append-only typed slab/ring buffer** sorted once in bulk (radix/timsort) on freeze/flush, backed by a lightweight SwissTable/ART index only for recent uncommitted read-your-own-writes lookups. Eliminates $O(\log N)$ pointer chasing per datom.
   - Add **pre-bound `AttrId` handles** and **typed batch builders** (`assert_i64_col`, `assert_fixed_bytes`) that bypass `TxVal` enum boxing, dynamic symbol-table hash lookups, and temporary `StrataStore` allocation for inline/fixed-width types, cutting per-datom CPU by ~3–5×.
   - Reuse a persistent WAL encoding scratch buffer on `SlateDb` instead of allocating a fresh `Vec<u8>` in `encode_wal_payload` on every transaction.
3. **Larger SSTable Extents (64–256 KB) + Hardware SIMD BLAKE3 (P3)**
   - Pack immutable L1/L2 runs into **64–256 KB extents** with a single SIMD BLAKE3 checksum per extent (plus optional 4 KB sub-block offset markers for point reads). Slashes header/checksum overhead from ~12% down to <1% and boosts sequential compaction I/O.
4. **Per-Attribute Index Control (`noindex`, `append_only`, `no_vae`) (P3)**
   - `AVE` is maintained for every attribute unless `noindex` is configured. Skipping `AVE` + `CollationKey16` (and `EAV` duplicate checks on append-only streams) for non-indexed payload attributes cuts index write amplification by 2×–3×.

---

### 2. Time Series (TimescaleDB-like Ingestion, Range Scans, Compression, Retention)

#### Why SLATE Is Currently Suboptimal Here
- Storing `(ts, device_id, metric1, metric2, ...)` as separate 21-byte `EavBlock` + 37-byte `AveBlock` datoms consumes ~60 bytes/datom (~300–600 bytes per 5-metric row) compared to ~2–8 bytes per sample in TimescaleDB Gorilla/Delta-of-Delta chunks, and scatters fields of a single sample across disjoint `AVE` attribute ranges.
- Dropping expired time windows currently requires individual datom retractions, tombstones, and full LSM compaction.

#### Optimization Steps & Rationale
1. **Time/Epoch-Partitioned Hypertable Grooves (P4)**
   - Allow declaring a **partition attribute** (e.g., `:metric/ts`) or **time-prefixed `eid` allocation** (high bits = time epoch, low bits = sequence). Route L0/L1/L2 runs into **time-bounded chunks** (`[t_min, t_max]`) tracked with `min_ts`/`max_ts` zone maps in `Manifest`.
   - *Why:* Time-range queries `[(>= ?ts t0) (<= ?ts t1)]` prune 99% of chunks in $O(1)$ without reading pages, and **`drop_older_than(t)`** unlinks expired chunks directly into `quarantine_extents` in $O(1)$ with **zero tombstones or compaction**.
2. **Columnar Delta/Gorilla Compression for Sealed L1/L2 Chunks (P4)**
   - Keep the logical `(e, a, v, op)` datom contract intact, while encoding immutable homogeneous L1/L2 columns with:
     - **Delta-of-Delta + Bitpacking** for timestamps and monotonic `eid`s (~1–2 bits/timestamp vs 8 bytes).
     - **Gorilla / Chimp XOR** for `f64` metrics, **Frame-of-Reference (FoR)** for bounded integers, and **Dictionary + RLE** for repeating tag attributes (`:sensor/region`).
   - *Why:* Yields **5×–15× smaller disk footprint** and **5×–10× faster sequential scans** (turning scans memory-bandwidth bound rather than I/O bound), still protected end-to-end by BLAKE3 over the compressed chunk.
3. **Wide-Sample Co-Located Chunks (P4)**
   - When a schema declares a fixed co-located attribute group (e.g., `(ts, device_id, cpu, mem, temp)`), physically store those attributes as aligned columnar arrays (`ts[]`, `device_id[]`, `cpu[]`, ...) inside one 64 KB chunk keyed by `(chunk_id, row_idx)`, while presenting standard virtual `(e, a, v)` datoms to `EAV`/Datalog. Gives Parquet/TimescaleDB density while preserving Datalog joins against relational metadata.

---

### 3. Analytics & Read Performance (DuckDB-like OLAP & Fast Point Reads)

#### Why SLATE Is Currently Bounded Here
1. **Row-oriented `Relation { rows: Vec<Vec<u64>> }` (`query.rs`)**: Every single intermediate tuple allocates a heap `Vec<u64>`, executes row-by-row `HashMap<Vec<u64>, Vec<usize>>` hash probes, and runs row-at-a-time aggregates—causing 5-way joins like `q5` to spend ~200–400 ms on 100k datoms.
2. **Entry cloning on every scan (`lsm.rs`)**: `scan_entity`, `scan_range`, and `scan_attr` allocate and return fresh `Vec<EavEntry>` / `Vec<AveEntry>` copies, even though `EavBlock` and `AveBlock` are *already* Structure-of-Arrays (`e[]`, `a[]`, `v[]`, `op[]`) cached as `Arc<Block>` in `BlockCache`.
3. **Single-threaded `RefCell<BlockCache>` & binary hash-join chains**: Blocks concurrent readers and can produce large intermediate cross-products in cyclic/multi-way Datalog joins.

#### Optimization Steps & Rationale
1. **Vectorized Columnar Execution (`DataChunk` of 2,048 rows) + Late Materialization (P2)**
   - Replace `Vec<Vec<u64>>` with **`ColumnarBatch { cols: Vec<AlignedVec<u64>>, sel: Vec<u32> }`**.
   - *Why:* Zero per-row heap allocations; filter predicates (`<`, `>`, `=`, `IN`) and hash probes run in tight SIMD-autovectorizable loops over 2,048-element slices. Carrying only `eid: u64` through joins (**late materialization**) defers resolving display/STRATA attributes until final projection or `PullSpec`.
2. **Zero-Copy SoA Block Cursors (P2)**
   - Replace `scan_* -> Vec<Entry>` with **streaming cursors** over `Arc<Block>` slices in `BlockCache` (or `mmap`). When only 1 run overlaps a key range (e.g., compacted L2), skip merge-sorting entirely and stream `blk.e[..cnt]` / `blk.v[..cnt]` straight into vectorized operators.
3. **Worst-Case Optimal Join (WCOJ / Leapfrog Triejoin) & Cardinality Stats (P5)**
   - Keep hash joins for star/OLAP queries, and add **Leapfrog Triejoin** over sorted `EAV`/`AVE`/`VAE` cursors for multi-way cyclic joins and recursive Datalog rules (`q5`, triangles, reachability) to prevent quadratic intermediate blowups.
   - Persist per-attribute **HyperLogLog sketches & equi-depth histograms** in `Manifest` so `planner.rs` selects optimal join orderings accurately.
4. **Value Zone Maps, Split-Block Bloom Filters, & Roaring Bitmaps (P4)**
   - Track `(min_v, max_v)` value zone maps and `e`/`v` Split-Block Bloom Filters in `EavBlockMeta` / `AveBlockMeta` to skip non-matching blocks in $O(1)$.
   - Maintain **Roaring bitmap** indexes for low-cardinality attributes (`:sex`, `:status`, `:region`) so multi-predicate filters intersect bitmaps at billions of rows/sec before touching value blocks.
5. **Morsel-Driven Parallel Execution & Lock-Free Page Cache (P5)**
   - Partition `L1`/`L2` chunks across worker threads (`rayon` / pool) with thread-local hash/aggregation tables, and replace `RefCell<BlockCache>` with a concurrent sharded Clock-Pro buffer pool (or `mmap` + checksum verification) for linear multi-core read scaling.

---

### 4. Blob Storage & Filesystem Workloads (S3/GCS-like)

#### Why SLATE Is Currently Unsuitable Here
- `StrataStore` keeps the entire `arena.words: Vec<u64>` **resident in RAM** and checkpoints it into `ArenaChunk`s. Storing 100 MB–10 GB blobs inside `StrataArena` (or `EavBlock`) would exhaust memory and stall checkpoints and `compact_and_vacuum()`.

#### Optimization Steps & Rationale
1. **Out-of-Line Content-Addressed Blob Store (`ValTag::BlobRef`) (P6)**
   - Add a dedicated **Blob Extent Store** (`blobs/*.pack` or sharded extent allocator) strictly separated from `StrataArena` and `BlockCache`.
   - Split blob payloads into **256 KB–4 MB chunks**, BLAKE3-hash each chunk (enabling content-addressed deduplication and end-to-end Merkle integrity), optionally compress with LZ4/Zstd, and store a compact chunk-list manifest.
   - Inside the datom `(e, :object/data, v)`, `v` stores only a **compact `BlobRef` (32-byte BLAKE3 root + byte length + extent pointer)**.
   - *Why:* Metadata queries, buckets, prefixes, ACLs, tags, and multipart manifests remain pure ACID Datalog over datoms, while multi-GB payloads bypass `StrataArena`, `EavBlock`, and `BlockCache` completely.
2. **S3 / POSIX Metadata Semantics via Native Datoms & MVCC (P6)**
   - Bucket/prefix listings (`list_objects("logs/2026/12/")`) map directly to `AVE` prefix range scans on `:obj/key`.
   - Extend `AVE` string comparison / add a **prefix-compressed ART or full-key leaf** for keys >16 bytes so deep S3 object paths don't collide on the 16-byte `CollationKey16` prefix.
   - Atomic renames, S3 multipart commit, conditional puts (`If-Match` / `If-None-Match`), and **zero-copy object versioning** fall out directly from SLATE's MVCC transactions, `:unique/identity`, and `SlateSnapshot` time-travel.
3. **Zero-Copy Streaming & Range I/O + Refcounted Quarantine GC (P6)**
   - `put_blob_stream` writes chunks directly to free blob extents + `sync_data()`, then commits only the tiny metadata datom (~100 bytes) in the WAL.
   - `get_blob_range(eid, offset, len)` resolves the chunk offsets from `BlobRef` and streams bytes straight from disk (`pread`/`sendfile`/`io_uring`) without buffering the object in memory or polluting the analytical page cache.
   - Reference-counted blob extents integrate with SLATE's **two-generation quarantine**, ensuring deleted/overwritten blobs are reclaimed safely after `Superblock` N+1 (with `secure_scrub` zeroing when requested).

---

## Verus Verification Strategy

To preserve SLATE's zero-`assume`/zero-`admit` verification guarantees as performance features land:
- **Verified in Verus**: Page/extent allocators & two-generation quarantine disjointness, WAL frame/group-commit framing & hash chaining, alternating Superblock invariants, compressed column codec bounds (`decode_*` panic/OOB freedom), and `BlobRef` refcount / extent-boundary safety.
- **Verified via Deterministic Simulation (`FaultySimStorage` / VOPR) + Differential Testing**: `io_uring`/thread-pool scheduling, background compaction coordination, lock-free cache eviction, cost-based planner heuristics, and vectorized SIMD kernels (paired with verified pure-Rust scalar reference specs, following `strata/src/hash.rs`).

