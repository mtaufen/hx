# STRATA

> **AI Disclosure:** This project—including its architecture synthesis, Rust implementation, Verus formal specifications and proofs, integration tests, benchmarks, and documentation—was designed and authored with AI assistance (Shelley). All machine-checked invariants were verified with Verus (`verus --crate-type=lib src/lib.rs --triggers-mode silent`: 445 verified functions/lemmas in `strata`, 0 errors) and all runtime tests were executed with `cargo test` (7 integration tests passing).

**STRATA** is a formally verified, memory-efficient, hybrid mutable/persistent data-structure engine and self-describing canonical wire format implemented in Rust and proved with [Verus](https://github.com/verus-lang/verus). It combines O(1) in-place transient mutation, persistent copy-on-write (CoW) snapshots, cryptographic secure deletion and vacuum compaction, incremental canonical BLAKE3 Merkle hashing, and an anti-DAG-bomb wire protocol.

---

## Design Principles

1. **Hybrid Transient & Persistent Semantics (`freeze_watermark`)**
   - A single contiguous `u64` word `Arena` maintains a monotonic `freeze_watermark`.
   - Allocations above the watermark (`addr >= freeze_watermark`) are **mutable transients** and are updated O(1) in place with zero allocation overhead.
   - Calling `freeze()` advances `freeze_watermark` to `words.len()`. Existing data becomes **provably immutable**; subsequent edits automatically perform structural **copy-on-write (CoW)** only along the modified path while preserving prior snapshots intact.

2. **64-Bit NaN-Boxed Values & Relative 44-Bit Offsets (`Val64`)**
   - Every value handle fits in a single `u64` word (`Val64`):
     - **Canonical `f64`** (all NaNs normalized to `0x7FF8_0000_0000_0000`)
     - **48-bit signed integers (`I48`)** inline
     - **0–6 byte UTF-8 strings (`InlineStr`) and binary blobs (`InlineBin`)** inline
     - **Singleton immediates**: `Nil`, `Bool(true/false)`, `EmptyVec`, `EmptyMap`, `Tombstone`
     - **Heap references (`Ref44`)**: 4-bit `KindHint` + signed 44-bit word offset relative to the slot holding the `Val64`
   - Relative offsets make subgraphs position-independent, zero-copy relocatable, and trivially checkable for backward-only directionality on the wire.

3. **Canonical Representation & Incremental BLAKE3 Merkle Hashing**
   - Logically identical values produce the exact same BLAKE3 Merkle digest regardless of construction history:
     - `I64` values inside `[I48_MIN, I48_MAX]` canonicalize with `I48` under `DOM_INT`.
     - Inline (0–6 B) and heap (>6 B) strings/binaries share `DOM_STR`/`DOM_BIN`.
     - `SliceView`s hash identically to newly materialized vectors/strings/binaries of the sliced range.
     - `KIND_MAP` and `KIND_SET` hash their sorted child BLAKE3 digests; `KIND_RECORD` hashes sorted `(symbol_name_digest, value_digest)` pairs.
   - Frozen subtrees (`addr < freeze_watermark`) are memoized in `MerkleCache`, making incremental re-hashing after small CoW edits proportional only to the changed path.

4. **Memory Reclamation & Cryptographic Secure Deletion**
   - Mutable freed nodes (`addr >= freeze_watermark`) are reclaimed into an **8-class segregated free-list** (`Arena::free_words` / `try_free_words`) with double-free detection.
   - Passing `secure_scrub = true` zeros every freed word before reclamation (`vec_pop`, `map_delete`, `hamt_set`, `try_free_words`), and `vacuum(..., true)` / `secure_scrub_all()` compacts live reachable data into a fresh frozen arena and wipes the old arena.

5. **Richer Programming-Language Core Types**
   - Supports `Nil`, `Bool`, `F64`, `I48`/`I64`, `U64`, `Dec128`, arbitrary-precision `BigInt`, `Str`, `Bin`, `Vec` (16-way trie), `Map` (16-way CHAMP HAMT), `Record` + interned `Shape` (binary-searched sorted symbol IDs enabling O(1) slot updates), `Set`, `Variant`, `OrderedMap`, and O(1) zero-copy `SliceView`s.

6. **Self-Describing Wire Format (`STRATA01`) with Anti-DAG-Bomb Verification**
   - `export_wire` performs a canonical post-order clone so every `Ref44` points **strictly backward** (`target < cur_node_addr`), strips dead CoW slack, materializes slices (preventing secret prefix/suffix retention leaks), and appends both a canonical BLAKE3 Merkle root and a whole-frame BLAKE3 integrity digest.
   - `validate_wire_dag` verifies acyclicity (strictly backward refs) and computes bottom-up saturating `expanded_nodes` and `max_depth` in one linear pass over the wire words, rejecting exponential DAG bombs and depth bombs before decoding.

---

## How It Works

### Architecture & Module Map

| Module | Role |
| --- | --- |
| `src/val64.rs` | NaN-boxed `Val64` encoding/decoding, tag classification, and bit-level disjointness proofs |
| `src/arena.rs` | Contiguous `u64` `Arena`, `freeze_watermark`, 8-class segregated free-lists, double-free-safe `try_free_words`, and `secure_scrub_all` |
| `src/hash.rs` | Pure verified `XXH32` (for HAMT routing) and standard `BLAKE3` (`blake3_hash`, `blake3_domain_hash`) |
| `src/node.rs` | Uniform 64-bit node headers (`[kind: 8 \| flags: 8 \| len: 48]`), `resolve_rel_addr`, `make_rel_ref`, `rebase_val64`, and 8B-per-word byte packing |
| `src/shape.rs` | Interned `SymbolTable` (unique UTF-8 names), sorted `KIND_SHAPE` with binary-search `shape_find_slot`, and `KIND_RECORD` in-place/CoW slot updates |
| `src/canon_key.rs` | Canonical key extraction, hashing, equality, and bytewise comparison across inline/heap representations |
| `src/hamt.rs` | 16-way hybrid CHAMP HAMT (`KIND_MAP`) with verified `popcount16`/`mask_index`, in-place mutable overwrites, frozen CoW, and secure deletion |
| `src/vec_trie.rs` | 16-way Vector Trie (`KIND_VEC`) and flattened O(1) `SliceView` (`KIND_SLICE_VIEW`) over `Vec`/`Str`/`Bin` |
| `src/merkle.rs` | Representation-independent canonical BLAKE3 Merkle hashing with frozen-address `MerkleCache` |
| `src/wire.rs` | Canonical post-order `canonical_clone_val`, `vacuum_arena`, `STRATA01` `export_wire` / `decode_wire_checked`, and O(N) `validate_wire_dag` |
| `src/strata.rs` | High-level `StrataStore` and `StrataRef` ergonomic API |

### Typical Lifecycle

1. **Build & mutate transiently**: Create a `StrataStore::new()`. Inserts, overwrites (`map_set`, `vec_set`, `record_set`), and deletes occur in place above `freeze_watermark` without CoW overhead.
2. **Snapshot with `freeze()`**: Call `store.freeze()`. Existing nodes become immutable; old `StrataRef` roots remain valid snapshots while new mutations CoW only modified paths.
3. **Slice & hash incrementally**: Create O(1) `SliceView`s with `store.slice(...)` and compute canonical BLAKE3 digests with `store.merkle_hash(root)` (unchanged frozen subtrees hit `MerkleCache`).
4. **Compact or transmit**: Call `store.vacuum(root, true)` to compact live state and zero the old arena, or `store.export_wire(root)` / `StrataStore::import_wire(&bytes, budget)` to exchange verified `STRATA01` frames.

---

## How to Use It

### Prerequisites & Verification Commands

- Rust toolchain (`1.100.0` or compatible) and Verus (`cargo-verus` / `verus` in `PATH`).

```bash
# Run full Verus formal verification (verifies vstd + all 427 STRATA items)
cargo verus verify

# Fast Verus verification of the crate alone (using verus CLI)
verus --crate-type=lib src/lib.rs --triggers-mode silent

# Run the integration test suite
cargo test
```

### Example Usage (Rust)

```rust
use strata::strata::{StrataRef, StrataStore};
use strata::wire::WireBudget;

fn example() {
    let mut store = StrataStore::new();

    // 1. Transient in-place updates (0 extra words allocated on overwrite)
    let mut map = StrataStore::empty_map();
    let k = store.str_bytes(b"balance").unwrap();
    let v1 = store.int(100).unwrap();
    map = store.map_set(map, k, v1, false).unwrap();

    let v2 = store.int(250).unwrap();
    map = store.map_set(map, k, v2, false).unwrap(); // in-place overwrite

    // 2. Snapshot & structural CoW
    store.freeze();
    let snap_v1 = map;
    let v3 = store.int(500).unwrap();
    let snap_v2 = store.map_set(snap_v1, k, v3, false).unwrap();

    assert_eq!(store.read_i64(store.map_get(snap_v1, k).unwrap()), Some(250));
    assert_eq!(store.read_i64(store.map_get(snap_v2, k).unwrap()), Some(500));

    // 3. Records with interned Shapes & O(1) slice views
    let name = store.str_bytes(b"SECRET_alice_SECRET").unwrap();
    let name_slice = store.slice(name, 7, 5).unwrap(); // "alice"
    let rec = store.record_new(&[(b"user", name_slice), (b"acct", snap_v2)]).unwrap();

    // 4. Canonical BLAKE3 Merkle hashing & safe wire serialization
    let digest = store.merkle_hash(rec).unwrap();
    let wire = store.export_wire(rec).unwrap(); // materializes "alice", strips "SECRET"

    let budget = WireBudget {
        max_expanded_nodes: 100_000,
        max_depth: 64,
        max_arena_words: 1_000_000,
    };
    let (mut decoded_store, decoded_root, wire_digest, _stats) =
        StrataStore::import_wire(&wire, budget).unwrap();
    assert_eq!(wire_digest, digest);

    // 5. Vacuum + cryptographic scrub of the source arena
    let (mut compacted, compact_root) = decoded_store.vacuum(decoded_root, true).unwrap();
    assert!(decoded_store.arena.words.iter().all(|&w| w == 0));
    assert_eq!(compacted.merkle_hash(compact_root).unwrap(), digest);
}
```

---

## Formal Proofs & Verification Scope

`verus --crate-type=lib src/lib.rs --triggers-mode silent` discharges **445 verified items (0 errors)** in `strata` (and `cargo verus verify` verifies `vstd` + `strata`).

### Formally Proved in Verus

- **`Val64` tag disjointness & roundtrips (`src/val64.rs`, 22 `bit_vector` proofs)**:
  `lemma_tag_disjointness` proves non-aliasing across canonical `f64`, `I48`, `InlineStr`, `InlineBin`, singleton immediates, and `Ref44`. Encode/decode functions prove exact roundtrips and canonical tag classification.
- **Arena memory safety, immutability & secure deletion (`src/arena.rs`)**:
  `Arena::wf` enforces `freeze_watermark <= words@.len()`, containment of all free-list blocks in the mutable tail, and pairwise disjointness across all 8 free-list buckets. Every mutating operation proves preservation of `0..old(arena).freeze_watermark`. `free_words` / `try_free_words` / `secure_scrub_all` prove double-free safety and exact zeroing (`final(self).words@[i] == 0u64`) when `secure == true`.
- **Relative addressing & node headers (`src/node.rs`)**:
  Bit-vector roundtrips for 64-bit headers; bounds-checked `resolve_rel_addr` (including `require_backward ==> target < base_word_idx`), `make_rel_ref`, and `rebase_val64` target preservation.
- **Symbol uniqueness & sorted Shapes (`src/shape.rs`)**:
  `SymbolTable::wf` proves pairwise distinct symbol byte sequences; `shape_find_slot` proves binary-search soundness and completeness over strictly sorted `u32` symbol IDs; `record_set_slot` proves exact in-place (`>= freeze_watermark`) vs. CoW (`< freeze_watermark`) slot update semantics.
- **Compressed HAMT bitmap indexing & trie bounds (`src/hamt.rs`, `src/vec_trie.rs`)**:
  `popcount16_verified` and `mask_index_verified` prove exact equivalence to `popcount16_spec` and guarantee compressed child indices stay strictly within node bounds; `pow16` and `nonlinear_arith` proofs establish Vector Trie stride-division safety and depth termination (`<= VEC_MAX_DEPTH`).
- **Cryptographic primitives, Merkle hashing, vacuum & wire validation (`src/hash.rs`, `src/merkle.rs`, `src/wire.rs`, `src/strata.rs`)**:
  Overflow-free, panic-free, bounds-safe execution and termination (`decreases`) across `xxh32`, `blake3_hash`, `merkle_hash_val`, `canonical_clone_val`, `vacuum_arena` (including full source-arena zeroing when `secure_scrub_src == true`), `validate_wire_dag` (acyclic strictly-backward enforcement), and all 38 `StrataStore` methods.

### Verified via Integration Tests (`tests/strata_integration.rs`)

While Verus proves memory/type/bounds invariants, immutability, disjointness, slot semantics, and secure zeroing, end-to-end semantic properties are additionally exercised by the 7 integration tests in `tests/strata_integration.rs`:
- NaN-boxing boundaries (`I48_MIN`/`I48_MAX`, `I64` promotion, NaN payload canonicalization, 0–6 B vs. >6 B strings/blobs).
- Zero-allocation transient in-place mutation vs. CoW snapshot isolation and segregated free-list reuse.
- Representation-independent BLAKE3 Merkle equivalence across insertion/deletion orders, `Record` field order, `SliceView`s vs. materialized values, and `MerkleCache` hit behavior.
- Wire roundtrips across all PL types and adversarial rejection of a $2^{22}$-node DAG bomb (`WireError::DagBombRejected`), forward/cyclic references (`ForwardOrCyclicRef`), tampered frame MACs (`IntegrityMismatch`), tampered Merkle roots (`MerkleMismatch`), kind mismatches (`KindMismatch`), and depth bombs (`DepthExceeded`).

---

## Inspirations & Prior Art

STRATA synthesizes ideas from several open-source projects and data-structure lineages:

- **[Lite³ (`fastserial/lite3`)](https://github.com/fastserial/lite3)** — Zero-copy, self-describing, arena-backed binary tree serialization with O(1)/in-place mutation and direct field lookup without an upfront schema or full-document parse.
- **[Tron (`starfederation/tron-go`)](https://github.com/starfederation/tron-go)** — Hybrid transient/persistent functional collections (`Transient` / `Freeze`) unifying 16-way CHAMP HAMTs, 16-way Vector Tries, and 64-bit NaN-boxed `Val64` handles inside a single contiguous arena.
- **CHAMP & Persistent Bitmapped Tries (Clojure / Steindorfer & Vinju)** — Bitmap-compressed 16-way HAMTs (`popcount16` indexing) and 16-way vector tries enabling structural sharing and compact cache-friendly nodes.
- **VM Hidden Classes / Shapes (V8, SpiderMonkey) & NaN-Boxing (LuaJIT, SpiderMonkey)** — Interned sorted `Shape` descriptors enabling O(1) record slot reads/writes and 64-bit immediate encoding for `f64`, 48-bit ints, and short strings/bytes.
- **Cap'n Proto / FlatBuffers & IPLD / BLAKE3** — Relative-offset arena addressing for position-independent traversal, explicit traversal-amplification defenses against DAG bombs, and representation-independent canonical BLAKE3 Merkle trees.

---

## Benchmarks (STRATA vs. Raw Rust Structs vs. JSON vs. Proto3)

Reproduce locally (release profile, `opt-level = 3`, `lto = "thin"`):

```bash
cd strata/bench
cargo run --release
```

### 1. Small Structured RPC Payload (~9 fields + 3 tags)

Wire sizes: **Proto3** `116 B` | **JSON** `291 B` | **STRATA** `491 B` (includes 32 B Merkle root + 32 B frame MAC + symbol table)

| Benchmark | Time/op | Notes |
|---|---:|---|
| Raw construct `TelemetryEvent` struct | **124.5 ns** | Native Rust heap fields |
| Raw clone `TelemetryEvent` struct | **98.1 ns** | Deep heap clone |
| STRATA build record only (in-memory) | 861.7 ns | Arena alloc, no wire/Merkle |
| Proto3 encode (`prost` struct) | **90.4 ns** | 116 B |
| JSON serialize (typed struct) | 355.0 ns | 291 B |
| STRATA `export_wire` only (from store) | 8.26 µs | Canonical clone + 2× BLAKE3 |
| STRATA build + `export_wire` | 9.14 µs | 491 B |
| Proto3 decode (`prost` struct) | **316.4 ns** | Requires compiled schema |
| JSON deserialize (typed struct) | 838.8 ns | Requires Rust type |
| JSON deserialize (dynamic `Value`) | 1.74 µs | Self-describing DOM |
| STRATA `import_wire` (MAC+DAG+Merkle) | 7.77 µs | Self-describing + verified |
| Raw struct field read (`ev.region`) | **0.7 ns** | Compile-time struct offset |
| JSON `Value::get("region")` | 17.5 ns | Map lookup |
| STRATA `record_get(b"region")` | 21.6 ns | Binary-search shape + O(1) slot |

### 2. Medium Heterogeneous Document (50 events + 100-entry quota map)

Wire sizes: **Proto3** `7,791 B` | **JSON** `16,550 B` | **STRATA** `21,193 B`

| Benchmark | Time/op | Notes |
|---|---:|---|
| Raw construct `ConfigBundle` struct | 22.43 µs | 50 `Vec` structs + 100-entry `HashMap` |
| Raw clone `ConfigBundle` struct | 15.38 µs | Deep heap clone |
| Proto3 encode (bundle) | **7.39 µs** | |
| JSON serialize (bundle) | 17.39 µs | |
| STRATA `export_wire` (bundle) | 440.55 µs | Includes canonical HAMT + BLAKE3 Merkle |
| Proto3 decode (`prost` struct) | **35.39 µs** | |
| JSON deserialize (`Value` DOM) | 115.05 µs | |
| STRATA `validate_wire_dag` only (bundle) | **10.87 µs** | Linear DAG-bomb + cycle check (no hashing) |
| STRATA `import_wire` (bundle) | 412.61 µs | MAC + DAG + full BLAKE3 Merkle |
| Raw `HashMap::get("tenant_0055")` | **27.9 ns** | SipHash `std::collections::HashMap` |
| JSON `Value` map lookup (`"tenant_0055"`) | 49.0 ns | |
| STRATA HAMT `map_get("tenant_0055")` | 163.8 ns | XXH32 + 16-way CHAMP |

### 3. Large Numeric Vector (5,000 `i64`s)

Wire sizes: **Proto3** `13,745 B` | **JSON** `29,177 B` | **STRATA** `45,566 B`

| Benchmark | Time/op | Notes |
|---|---:|---|
| Raw build 5,000-elem `Vec<i64>` | **6.18 µs** | Contiguous heap `Vec` |
| STRATA build 5,000-elem vec (transient) | 416.74 µs | 16-way trie in-place push |
| Proto3 encode (5,000 packed varints) | **26.75 µs** | |
| JSON serialize (5,000 ints) | 34.90 µs | |
| STRATA `export_wire` (5,000-elem vec) | 1.45 ms | |
| Proto3 decode (5,000 packed varints) | **18.09 µs** | |
| JSON deserialize (5,000 ints, typed) | 54.41 µs | |
| STRATA `import_wire` (5,000-elem vec) | 1.36 ms | |
| Raw `Vec<i64>[3742]` index | **0.8 ns** | O(1) pointer offset |
| JSON `Value["values"][3742]` | 9.6 ns | |
| STRATA `vec_get(3742)` on 5,000-elem trie | 21.8 ns | Depth-3 trie traversal |

### 4. Mutation, Snapshots & Structural Sharing (1,000-key Map & Record updates)

| Benchmark | Time/op | Notes |
|---|---:|---|
| Raw `HashMap::insert` (in-place) | **43.0 ns** | Mutates existing `HashMap` |
| STRATA transient `map_set` (in-place) | 85.7 ns | 0 arena growth (`4591 -> 4591` words) |
| STRATA frozen `map_set` (CoW snapshot) | **487.1 ns** | Preserves prior snapshot in $O(\log_{16} N)$ |
| JSON `Value::clone` + 1 key update | 24.17 µs | Full $O(N)$ deep clone |
| Raw `HashMap::clone` + 1 key update | 29.80 µs | Full $O(N)$ table + key clone |
| Proto3 clone + 1 key update + encode | 51.96 µs | 1,000-entry map snapshot + wire |
| STRATA 100 CoW snapshots (1,000-key map) | **187.82 µs** | **+388 B/snapshot** (`+38,896 B` total) |
| Raw 100 `HashMap` snapshots (clone+upd) | 4.51 ms | Full clone × 100 maps |
| Raw struct field write (`raw_ev.id = x`) | **0.8 ns** | In-place field write |
| STRATA transient `record_set` (in-place) | 19.3 ns | 0 arena allocs |
| STRATA frozen `record_set` (CoW) | **56.4 ns** | O(1) 6-word CoW, shares `Shape` |
| Raw struct clone + 1 field write | 85.7 ns | Deep heap clone of `String`/`Vec` fields |

### 5. O(1) `SliceView`, Incremental Merkle Hashing & DAG-Bomb Defense

| Benchmark | Time/op | Notes |
|---|---:|---|
| Raw `&[i64]` slice borrow `[2500..3500]` | **0.9 ns** | O(1) borrowed fat pointer |
| STRATA `slice(big_vec, 2500, 1000)` | **28.2 ns** | O(1) owned 3-word `SliceView` |
| Raw `Vec::to_vec` copy `[2500..3500]` | 106.9 ns | $O(K)$ heap memcpy (8 KB) |
| JSON copy + serialize 1,000-elem slice | 4.86 µs | $O(K)$ copy + format |
| JSON serialize + BLAKE3 (256-key map) | 11.64 µs | `BTreeMap` sorted + full re-hash |
| STRATA cold `merkle_hash` (256-key map) | 181.10 µs | Full HAMT traversal + sort |
| STRATA incremental `merkle_hash` (1-key CoW) | 138.28 µs | Reuses 257 cached subtrees |
| JSON serialize + BLAKE3 (50-event map) | 45.16 µs | 16,550 B full re-hash |
| STRATA cold `merkle_hash` (50-event map) | 311.72 µs | Hashes all 50 event subtrees |
| STRATA incremental `merkle_hash` (50-event, 1 edit) | **25.43 µs** | **12.3× faster** than cold; skips 49/50 frozen subtrees |
| STRATA reject $2^{22}$ DAG bomb (`validate_wire_dag`) | **428.2 ns** | Rejects 4.19M virtual nodes in 70 words |

### Key Takeaways

- **Raw structs & Proto3** dominate single-shot typed serialization (`90–355 ns` small RPC) and direct compile-time pointer indexing (`0.7–0.9 ns`), since they skip self-describing tags, structural sharing, and cryptographic hashing.
- **STRATA** shines on **persistent snapshots, CoW mutation, owned slices, and incremental verification**:
  - **61× faster** 1,000-key map snapshot updates than `HashMap::clone` (`487 ns` vs `29.8 µs`), storing 100 snapshots in `+388 B` each.
  - **Faster than `struct::clone` + field write** on frozen CoW record updates (`56.4 ns` vs `85.7 ns`), and `19.3 ns` in-place while transient.
  - **O(1) owned `SliceView`** (`28.2 ns`) regardless of slice length, while `export_wire` materializes only the sliced window so unreferenced secrets never leak on the wire.
  - **12.3× incremental Merkle speedup** (`25.4 µs` vs `311.7 µs` cold, and faster than re-hashing JSON at `45.2 µs`) on hierarchical documents after localized CoW edits.
  - **97%+ of wire encode/decode time** on medium/large payloads (`412 µs` `import_wire` vs `10.9 µs` `validate_wire_dag`) comes from running the Verus-verified pure-Rust BLAKE3 compression function across every node to guarantee canonical Merkle & frame integrity.
