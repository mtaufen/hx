# LATTICE — Formally Verified Homoiconic Dialect Kernel, Proof-Producing E-Graph, and Multi-Dialect Compiler

`lattice` is an experimental, formally verified compiler/IR substrate built on **`strata`** (canonical BLAKE3 Merkle DAGs + `STRATA01` wire format) and **`slate`** (embedded Datalog / WCOJ relational store).

## Architecture

- **`src/term.rs` (Verus-verified):** Hash-consed `TermPool` DAG with explicit de Bruijn indices (`BVar`), metavariables (`Meta`), and arbitrary binder-aware `Op { dialect, op, bind_mask, args }` nodes. Includes verified structural equality (`terms_struct_eq`), binder shifting (`shift_bvar`), and capture-avoiding substitution (`subst_bvar`), plus pattern instantiation checking (`matches_inst`).
- **`src/proof.rs` (Verus-verified):** Linear-time memoized equational proof checker (`verify_proof`) with zero axioms/admits, supporting `Refl`, `Symm`, `Trans`, `Cong`, `AxiomInst`, `BetaReduce` (supporting `core::lam`/`core::let`/`ssa::let`), `ConstFold` (`arith` checked 64-bit arithmetic), `TreeReduce` (Barry Jay's 3-rule `Δ` Tree Calculus), `TriageReduce` (Bader's 5-rule `▽` Triage Calculus — `DIALECT_TRIAGE`), and `CapReduce` (`DIALECT_CAP`: capability attenuation fusion, attenuation-load commutation, same/sub-slice load-after-store forwarding, cross-object store commutation, and dead-store-before-`secure_scrub` elimination).
- **`src/cap.rs` (Verus-verified, Phase L4):** Twizzler-inspired object-relative capability & FOT kernel (`CapHeap`, `CapPtr`, `FOTEntry`, `PERM_{READ,WRITE,EXEC,GRANT,SCRUB,ALL}`), monotonic attenuation (`attenuate`), generation-checked loads/stores (`cap_load`/`cap_store`), Foreign Object Table cross-object edges (`add_fot_edge`/`deref_fot`), and full-region `secure_scrub_region` (zeroes all words and bumps generation to invalidate stale aliases).
- **`src/dialect.rs`:** `TermBuilder`, `ProofBuilder`, starter `RuleBook` (`core`, `arith`, `ssa`, `cap`), proof-producing evaluators (`eval_arith_with_proof`, `beta_step_with_proof`, `tree_eval_with_proof`, `triage_eval_with_proof`), pure `Δ` & `▽` combinators (`I`, `K`, `B`, `S`, `triage_fst_comb`, `triage_snd_comb`), `strata::val64` position-independent `Ref44` capability offset encoding + `StrataStore` FOT Merkle codecs (`encode_cap_strata`/`decode_cap_strata`), and `strata` `Val64` Merkle hashing + `STRATA01` wire serialization (`export_term_wire` / `import_term_wire`).
- **`src/store.rs`:** `LatticeStore<S>` backed by `slate::SlateDb`, storing content-addressed terms, Unison-style named bindings (`define_name`/`resolve_name`/`resolve_hash_prefix`), persisted rewrite rules (`put_rule`/`load_rules`), verified equivalence proofs (`put_verified_proof`), and Datalog equivalence queries (`query_proved_eq`).
- **`src/egraph.rs` (Phase L2 + L4):** Proof-producing slotted/de-Bruijn `EGraph` with Nieuwenhuis-Oliveras proof-forest explanation (`explain`, `prove_equiv`), bounded equality saturation (`saturate_with_budget`) combining `RuleBook` axioms with `ConstFold`, `BetaReduce`, `TreeReduce`, `TriageReduce`, and `CapReduce`, `simplify_and_verify` (certified by `verify_proof`), and `slate`-backed relational e-matching (`materialize_slate_db` / `ematch_via_slate_query`) leveraging `slate::wcoj` Leapfrog Triejoin on cyclic patterns.
- **`src/lower.rs` (Phase L3 + L4):**
  - **Core λ-Calculus → Pure Tree Calculus (`Δ`) & 5-Rule Triage (`▽`):** Bracket abstraction (`lower_core_to_tree`, `denote_core_to_triage`) eliminating binders via combinators built strictly from `Δ` or `▽`, with machine-checked equivalence certificates (`lower_and_prove_core_app_equiv`) and jet soundness oracle (`verify_jet_against_triage`: proves fast compilation equivalences directly in `core`/`arith` while cross-checking denotational equivalence under 5-rule `▽` Triage).
  - **Arith → SSA (`DIALECT_SSA`):** Linear ANF `OP_SSA_LET` register-chain lowering (`lower_arith_to_ssa_with_proof`) with complete `ProofPool` translation-validation proofs checked by `verify_proof` and deterministic `eval_ssa` execution.
  - **Capability-Checked Execution (`DIALECT_CAP`):** Deterministic interpreter (`eval_cap_expr`) running `DIALECT_CAP` + `DIALECT_ARITH` programs directly on `CapHeap`.
- **`src/syntax.rs` (Phase L4b):** S-expression reader (`read_sexps`), Flatt sets-of-scopes hygienic macro expander (`defmacro`), surface elaborator (`lam`, `let`, `pair`/`fst`/`snd`, `+`/`-`/`*`/`neg`, `Δ`/`tapp`, `▽`/`napp`/`triage`, `(match ... (leaf ...) ((stem u) ...) ((fork u v) ...))`, `#hash` prefix resolution, named defs, `?meta` vars), and `LatticeSession` supporting `(def)`, `(rule)`, `(prove)`, `(assert-eq)`, `(check-pred)`, and `(prove-jet)`.

## Verification, Tests & Benchmarks

Verified with `cargo verus verify` (zero `assume` / `admit` / `external_body` in `lattice` and `slate`):
- **`vstd`**: **2,357 verified, 0 errors**
- **`strata`**: **547 verified, 0 errors**
- **`slate`**: **369 verified, 0 errors**
- **`lattice`**: **145 verified, 0 errors**
- **Tests**: `cargo test --release` passes **19/19** (`l1_tests` 5/5, `l2_tests` 3/3, `l3_tests` 3/3, `l4_tests` 4/4, `l4b_tests` 4/4).

Measured in `--release` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`) via `lattice-bench`:

| Benchmark | Result |
|---|---|
| Raw Rust arithmetic baseline `((x+0)*1 + (y-y) + 7)` | **0.8 ns/op** |
| `verify_proof()` alone (9 proof steps) | **178.7 ns/op** (~19.9 ns/step) |
| `EGraph::simplify_and_verify` (`arith` + AC rules, 3 / 6 iters) | **773.05 µs/op** / **15.47 ms/op** |
| `lower_arith_to_ssa_with_proof` + `verify_proof` / `eval_ssa()` | **15.77 µs/op** / **255.5 ns/op** |
| `EGraph::simplify_and_verify` (`CapReduce` forwarding + atten) / `eval_cap_expr()` | **59.21 µs/op** / **248.6 ns/op** |
| Fast Option A `EGraph::prove_equiv` (`core fst(pair) == id`) | **9.38 µs/op** |
| `verify_jet_against_triage` (fast + 5-rule `▽` denotation oracle) | **15.36 µs/op** |
| Turner `{I,K,B,C,S}` `denote_core_to_triage` + DAG-memoized `triage_eval` (`compose K I ▽`) | **14.80 µs/op** |
| `export_term_wire` (12 nodes) / `import_term_wire_bounded` (914 B) | **32.87 µs/op** / **18.20 µs/op** |
| `TermBundle::from_bytes + import_bundle` (4,306 B w/ `ProofCert`, open DB / fresh DB) | **162.32 µs/op** / **7.62 ms/op** |

```bash
source "$HOME/.cargo/env"
# Pure-Rust Verus verification (zero axioms/admits):
verus --crate-type=lib --cfg verus_only src/lib.rs --triggers-mode silent
# Full workspace Cargo + Verus verification:
cargo verus verify
# Runtime integration tests (release):
cargo test --release
# Release benchmarks (opt-level=3, LTO=thin):
cargo run --release --manifest-path bench/Cargo.toml
```
