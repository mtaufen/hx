# Verus & High-Performance Rust Practices (Lessons from `strata`)

This document captures concrete verification patterns, architectural invariants, and performance lessons learned while building and optimizing `strata/` (547 Verus-verified items, 0 errors, 0 `assume`/`admit`).

---

## 1. Architecture Patterns That Make Verus Proofs Tractable

### A. Index-Based Flat Storage Over Pointers & Lifetimes
- **`Vec<u64>` / typed slice storage + relative offsets**: Instead of modeling self-referential lifetimes or raw pointers in Verus, represent heap/paged structures as flat arrays (`Arena::words: Vec<u64>`) indexed by `usize` addresses or signed relative `Ref44` offsets.
- **Validity becomes arithmetic**: Node well-formedness reduces to `addr + len <= arena@.len()` and tag/bounds checks that Z3 discharges rapidly without complex separation logic.

### B. Monotonic `freeze_watermark` for Hybrid In-Place + CoW Mutation
- Partition storage into `[0, freeze_watermark)` (**provably immutable**) and `[freeze_watermark, len)` (**mutable transient**).
- Core frame invariant across mutating operations:
  - `old(arena).freeze_watermark() <= final(arena).freeze_watermark()`
  - `forall |i: int| 0 <= i < old(arena).freeze_watermark() ==> final(arena)@[i] == old(arena)@[i]`
- **Payoff**: Persistent snapshots (`freeze()`), O(1) memoized `MerkleCache` hits on frozen addresses, and `SliceView` immutability follow directly from that single monotonic prefix invariant.

### C. Explicit `MAX_DEPTH` Termination & DoS Protection
- Always pass `depth: usize` with `requires depth <= MAX_DEPTH` and `decreases MAX_DEPTH - depth` on recursive tree/DAG/query-plan traversals (`HAMT`, `VecTrie`, `canonical_clone_val`, `merkle`).
- This simultaneously satisfies Verus termination checks and enforces bounded recursion depth against adversarial inputs.

---

## 2. Verus Proof Hygiene & Z3 Performance

1. **Isolate `by(bit_vector)` and `by(nonlinear_arith)` in tiny lemmas**:
   - Never mix bit-shift/mask packing (`Val64` NaN-boxing, `NodeHdr` packing, `popcount16`) or `/`/`%` math (`w / 64`, `w % 64` in `free_map` bitsets) directly inside large `while`-loop bodies.
   - Extract small pure helper lemmas (`assert(...) by(bit_vector)` / `assert(...) by(nonlinear_arith)`) with crisp `requires`/`ensures`. This keeps `verus` verification under a few seconds per module.
2. **Factor `while`-loop invariants into named `spec fn`s**:
   - Long inline quantifiers inside loops degrade solver stability and trigger timeouts. Wrap invariants (`spec_free_map_sound`, `spec_disjoint_from_all`) in `open spec fn` predicates with clean `#[trigger]` terms.
3. **Keep `#[verifier::external_body]` razor-thin**:
   - When wrapping an external SIMD/I/O crate (like `blake3`), keep a **pure-Rust verified reference implementation** (`PureBlake3Hasher` in `strata/src/hash.rs`) alongside the gated `#[cfg(feature = "...")]` fast path (`FastBlake3Hasher`), and verify integration tests check exact byte-for-byte parity between the two!
4. **Watch out for unused-variable warnings from ghost reasoning**:
   - Ghost-adjacent locals used only inside `proof { ... }` / `assert(...)` blocks trigger `rustc` unused-variable warnings under `cargo test`. Prefix proof-only witnesses or move them into `ghost` bindings (`let ghost alen = ...;`) when not needed in exec code.

---

## 3. High-Performance Rust Lessons (Measured in `strata/bench`)

1. **O(1) Auxiliaries Over Linear Scans**:
   - Replacing linear free-list overlap scans with an open-addressed `Vec<u64>` bitset (`free_map`) and replacing linear symbol/shape scans with FNV-1a open-addressed tables (`SymbolTable`, `ShapeCache`) kept the on-disk/arena format identical while removing $O(N)$ hotspots.
2. **Bottom-Up Bulk Builders Beat Element-by-Element Transient Inserts**:
   - `vec_from_slice` builds a 16-way trie bottom-up chunk-by-chunk with known capacity (`55.99 µs` vs `153.71 µs` for 5,000 `i64` pushes — **2.75× faster**). Apply this lesson to bulk transaction / index loading in `slate`!
3. **Cache Frozen Subtree Digests & Choose Appropriate Integrity Tiers**:
   - Memoizing Merkle hashes at `addr < freeze_watermark` in an open-addressed `MerkleCache` cut incremental re-hashing by **33–39×** (`3.13 µs` vs `104.5 µs` on a 256-key map).
   - Giving callers explicit integrity tiers (`FullMerkleAndMac`, `MacOnly`, `NoHash`) cut small/medium wire import by **7–27×** while preserving structural `validate_wire_dag` anti-DAG-bomb checks in all modes.
4. **Bulk Little-Endian I/O & Pre-Sized Buffers**:
   - Writing/reading `u64` words via `to_le_bytes` / `copy_from_slice` into `Vec::with_capacity` avoids per-byte reallocation and bounds checks.
5. **Avoid Accidental Debug-Only Benchmarking**:
   - Always evaluate performance in `--release` (`opt-level = 3, lto = "thin"`), including comparisons against raw Rust structs (`Vec`, `HashMap`) and mainstream formats (`serde_json`, `prost`).

---

## 4. Dual-Build Gotchas (`verus` vs `cargo`)

- `verus` evaluates `verus! { ... }` with `verus_keep_ghost` and `verus_only`; `cargo test` erases `ghost`/`spec`/`proof` items.
- Use `#[cfg_attr(verus_keep_ghost, ...)]` or put proof helpers inside `verus! { ... }` rather than assuming `cargo` sees Verus attributes.
- Run **both** `verus --crate-type=lib src/lib.rs --triggers-mode silent` (or `cargo verus verify`) **and** `cargo test` before committing any milestone.
