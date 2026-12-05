# SLATE Performance Optimization Plan (OLTP, Time Series, OLAP, Blob Storage)

This document outlines the optimization roadmap for pushing **SLATE** near hardware/algorithmic performance limits across **transaction processing (TigerBeetle-class)**, **time series (TimescaleDB-class)**, **analytics (DuckDB-class)**, and **blob/filesystem storage (S3/GCS-class)** while keeping the **datom model (`E, A, V, op`)**, **Datalog query semantics**, and **Verus formal verification** intact.

> **Guiding Principle:** Preserve the logical datom + Datalog contract at the API and planner boundary while specializing the physical storage layouts and vectorized execution operators underneath.

---

## Current Baseline (Post-WAL Commit `cbc46ef`)

Measured on `/tmp` (`/dev/vda`) with `FileStorage` + `fdatasync`:
- `pure-write batch=1`: **1,757.3 rec/s** (`1,757.3 tx/s`, `p50=257 µs`, `1.30 MB`)
- `pure-write batch=10`: **20,579.0 rec/s** (`2,057.9 tx/s`, `p50=278 µs`, `3.61 MB`)
- `pure-write batch=100`: **92,731.7 rec/s** (`927.3 tx/s`, `~371k datoms/s`, `p50=729 µs`, `6.23 MB`)
- `pure-write batch=1000`: **85,925.5 rec/s** (`85.9 tx/s`, `p50=4.88 ms`, `p99=126.5 ms`, `33.41 MB`)
- `mixed-50/50`: **1,625–2,542 pairs/s** (`17.02 MB`)
- In-memory Datalog (20k entities / 100k datoms): `add-all` **78.8 ms**, `q1` **0.50–0.62 ms**, `q5` (5-way join) **194–405 ms**

### Current Architectural Bottlenecks
1. **Write path (`tx.rs`, `lsm.rs`, `wal.rs`)**:
   - Single-writer synchronous `fdatasync` per `transact()` bounds unbatched `tx/s`.
   - Fixed 1 MiB WAL (`WAL_PAGES = 256`) forces synchronous `flush_and_commit()` + compaction stalls (`p99=126 ms` at `batch=1000`).
   - Per-datom `BTreeMap` insertions in `EavGroove.mem`, `AveGroove.mem`, and `VaeGroove.mem` + `CollationKey16` construction + dynamic symbol lookups limit `rec/s` and `datoms/s`.
   - 4 KB immutable blocks (`CAP_EAV=192`, `CAP_AVE=108`) inflate metadata/checksum overhead (~12%) and syscall count during compaction.
2. **Read & analytical path (`query.rs`, `lsm.rs`, `planner.rs`)**:
   - Row-oriented intermediate `Relation { rows: Vec<Vec<u64>> }` allocates a `Vec<u64>` per intermediate tuple.
   - `scan_*` methods clone decoded entries into `Vec<EavEntry>` / `Vec<AveEntry>` rather than streaming zero-copy slices from `EavBlock` / `AveBlock` SoA arrays.
   - Single-threaded `RefCell<BlockCache>` and binary hash-join chains limit OLAP multi-join throughput (`q5`) and multi-core scaling.
3. **Time-series & Blob path (`arena_log.rs`, `db.rs`)**:
   - `StrataStore` keeps `arena.words: Vec<u64>` fully resident in RAM; unsuitable for multi-GB blob payloads.
   - Uncompressed 4 KB EAV/AVE blocks waste ~5×–15× space on monotonic time-series metrics and require tombstone compaction for TTL drops.

---

## Optimization Roadmap

### Phase P1: Group Commit, Larger Pre-Allocated WAL, & Async Compaction
**Targets:** `tx/s` (concurrent), `p99` write latency

1. **Group Commit (`IORING_OP_WRITE` + `IORING_OP_FSYNC` / dedicated WAL flusher)**:
   - Coalesce concurrent callers' pending transactions into one contiguous WAL frame batch and one `fdatasync`, acknowledging all writers in the group together.
2. **Configurable Pre-Allocated WAL (64–256 MiB via `fallocate`)**:
   - Eliminates inode metadata updates on `fdatasync` and decouples commit latency from checkpoint cadence.
3. **Background Checkpoint & L0→L1→L2 Compaction Worker**:
   - Freeze `mem` + switch active WAL epoch asynchronously on a background thread using immutable `Arc` snapshots so writers never hit `126 ms` `p99` compaction pauses.

*Expected impact:* `tx/s` scales from **1.7k** to **30k–100k+ concurrent tx/s**; `p99` drops from **126 ms** to **<2 ms**.

---

### Phase P2: Vectorized Columnar Execution & Zero-Copy Block Cursors
**Targets:** Read latency (`q1`–`q5`, aggregations), point-read CPU

1. **Columnar `DataChunk` Engine (2,048-row batches + Selection Vectors)**:
   - Replace `Relation { rows: Vec<Vec<u64>> }` with `ColumnarBatch { cols: Vec<AlignedVec<u64>>, sel: Vec<u32> }`.
   - Zero per-row heap allocations; push predicates (`<`, `>`, `=`, `IN`) into SIMD-friendly loops.
2. **Late Materialization**:
   - Carry only `eid: u64` through joins and resolve payload/STRATA attributes only for surviving rows in the final projection / `PullSpec`.
3. **Zero-Copy SoA Cursors**:
   - `EavBlock` and `AveBlock` are already SoA (`e[]`, `a[]`, `v[]`, `op[]`). Replace `scan_* -> Vec<Entry>` with zero-copy cursors streaming directly over `Arc<Block>` slices in `BlockCache` (skipping merge-sort completely when only 1 run overlaps).

*Expected impact:* **5×–20× speedup** on analytical scans, joins (`q5`), and aggregations.

---

### Phase P3: Flat Write Buffers, Typed Fast Path, & 64–256 KB Extents
**Targets:** `rec/s`, `datoms/s`, write amplification

1. **Append-Only Flat Memtable + Bulk Radix/TimSort**:
   - Replace per-datom `BTreeMap` insertions with flat typed slab buffers sorted once on freeze/flush, backed by a lightweight SwissTable/ART index only for uncommitted read-your-own-writes lookups.
2. **Pre-Resolved `AttrId` & Typed Batch Ingestion API**:
   - Provide `TxBatch` with pre-resolved `AttrId` handles and unboxed typed arrays (`&[u64]`, `&[i64]`, `&[f64]`), bypassing `TxVal` boxing, symbol-table hash lookups, and temporary `StrataStore` allocation.
   - Reuse a scratch buffer on `SlateDb` for WAL serialization (`encode_wal_payload`).
3. **64–256 KB Immutable L1/L2 Extents + SIMD BLAKE3**:
   - Pack sorted runs into larger extents with a single SIMD BLAKE3 checksum per extent (optional 4 KB sub-block index offsets for fast point seeks), cutting header overhead from ~12% to <1%.
4. **Fine-Grained Index Flags (`noindex`, `append_only`, `no_vae`)**:
   - Skip `AVE` / `CollationKey16` construction for non-queried payload attributes, cutting write amplification by ~2×.

*Expected impact:* **300k–600k `rec/s`**, **1.2M–2.5M `datoms/s`**.

---

### Phase P4: Time-Series Chunking, Columnar Compression, & Zone Maps
**Targets:** Time-series ingest/scan throughput, disk footprint, retention drops

1. **Time/Epoch-Partitioned Hypertable Grooves**:
   - Allow declaring a time partition attribute (or time-prefixed `eid`s) so L0/L1/L2 blocks group into `[t_min, t_max]` time chunks in `Manifest`.
   - `drop_older_than(t)` unlinks expired chunks directly into `quarantine_extents` in $O(1)$ without tombstones or compaction.
2. **Columnar Compression for Sealed L1/L2 Chunks**:
   - Expose exact `(e, a, v, op)` datom iterators over compressed homogeneous columns:
     - **Delta-of-Delta + Bitpacking** for timestamps and monotonic `eid`s.
     - **Gorilla/Chimp XOR** for `f64` metrics, **Frame-of-Reference (FoR)** for integers, **Dictionary + RLE** for repeating tags.
3. **Wide-Sample Co-Located Chunks**:
   - Pack fixed-schema entity attribute groups (`ts`, `device_id`, `cpu`, `mem`) contiguously inside one 64 KB columnar chunk while presenting standard virtual datoms to Datalog.
4. **Value Zone Maps, Split-Block Bloom Filters, & Roaring Bitmaps**:
   - Store per-chunk `(min_v, max_v)` value zone maps and `e`/`v` Bloom filters in block metadata.
   - Maintain **Roaring bitmap** indexes for low-cardinality attributes (`:sex`, `:status`, `:region`) for fast multi-predicate intersection.

*Expected impact:* **5×–15× smaller disk footprint**, **10×–100× faster range scans & retention drops**.

---

### Phase P5: Worst-Case Optimal Joins (WCOJ), Morsel Parallelism, & Lock-Free Cache
**Targets:** Complex Datalog joins (`q5`, cyclic/graph queries), multi-core scaling

1. **Leapfrog Triejoin (WCOJ)**:
   - Execute multi-way cyclic joins and recursive rules via Leapfrog Triejoin directly over sorted EAV/AVE/VAE cursors to avoid quadratic intermediate blowups.
2. **Cardinality Histograms & HyperLogLog**:
   - Persist per-attribute HyperLogLog sketches and equi-depth histograms in `Manifest` for accurate join-order selection in `planner.rs`.
3. **Morsel-Driven Parallel Execution & Lock-Free Page Cache**:
   - Partition `L1`/`L2` chunks across CPU threads with thread-local hash/aggregation tables (`rayon` / worker pool).
   - Replace `RefCell<BlockCache>` with a concurrent sharded Clock-Pro buffer pool (or `mmap` + checksum verification).

*Expected impact:* Linear multi-core read scaling and elimination of intermediate join blowups.

---

### Phase P6: Out-of-Line Content-Addressed Blob Store (`ValTag::BlobRef`)
**Targets:** S3/GCS-like object throughput (`GB/s`), bounded RAM

1. **Separated CAS Blob Extent Store**:
   - Add `ValTag::BlobRef` storing a compact handle `(blake3_root, byte_len, chunk_manifest_ptr)` inside the datom `(e, :object/data, v)` while keeping large payloads out of `StrataArena` and `BlockCache`.
   - Split blobs into 256 KB–4 MB content-addressed chunks (BLAKE3-verified, optional LZ4/Zstd) in dedicated extent files integrated with two-generation quarantine refcounting + `secure_scrub`.
2. **Zero-Copy Streaming & Range I/O**:
   - `put_blob_stream` writes chunks directly + `sync_data()`, committing only a tiny metadata datom to the WAL.
   - `get_blob_range(eid, offset, len)` streams chunks directly via `pread`/`sendfile`/`io_uring` without full-object RAM buffering.
3. **Full-Key Prefix Index for Long Object Keys**:
   - Extend `AVE` string comparison or add a prefix-compressed ART/block leaf for keys >16 bytes so deep S3 paths (`bucket/2026/12/05/...`) support fast ordered prefix listing without `CollationKey16` collisions.

*Expected impact:* Streams large objects at disk/NIC speed with **zero `StrataArena` memory bloat**, while keeping S3 metadata, versioning (`SlateSnapshot`), ACLs, and conditional puts transactional in Datalog.

---

## Verus Verification Strategy

To preserve SLATE's zero-`assume`/zero-`admit` verification guarantees as performance features land:
- **Verified in Verus**: Extent allocators & two-generation quarantine disjointness, WAL frame/group-commit framing & chaining, alternating Superblock invariants, compressed column codec bounds (`decode_*` panic/OOB freedom), and `BlobRef` refcount/extent-range safety.
- **Verified via Deterministic Simulation (`FaultySimStorage` / VOPR) + Differential Testing**: `io_uring`/thread scheduling, background compaction coordination, lock-free cache eviction, cost-based planner heuristics, and SIMD execution kernels (paired with verified pure-Rust scalar specs).
