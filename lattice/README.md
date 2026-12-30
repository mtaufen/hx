# LATTICE — Formally Verified Homoiconic Dialect Kernel, Proof-Producing E-Graph, and Multi-Dialect Compiler

`lattice` is an experimental, formally verified compiler/IR substrate built on **`strata`** (canonical BLAKE3 Merkle DAGs + `STRATA01` wire format) and **`slate`** (embedded Datalog / WCOJ relational store).

## Architecture

- **`src/term.rs` (Verus-verified):** Hash-consed `TermPool` DAG with explicit de Bruijn indices (`BVar`), metavariables (`Meta`), content-addressed cross-term references (`Ref { hash_idx }` backed by `TermPool::hashes`), mutual-recursion SCC references (`CycleRef { member_idx }`), and arbitrary binder-aware `Op { dialect, op, bind_mask, args }` nodes. Includes verified DAG well-formedness (`check_pool_wf`), structural equality (`terms_struct_eq`), binder shifting (`shift_bvar`), capture-avoiding substitution (`subst_bvar`), and pattern instantiation checking (`matches_inst`).
- **`src/tree_core.rs` (Verus-verified, Phase L4c):** Canonical big-step Call-by-Value 5-rule Triage Calculus (`Comb`: `Lf`/`Sm`/`Fk`, Bader / Jay 2026 `S`-rule `△ (△ x) y z ⟶ x z (y z)`), quantifier-free height-indexed `spec_evaln_opt`, proved determinism (`lemma_eval_deterministic`), sound & complete fuel-bounded evaluator (`run_tree`), runtime-transparent `label[n]` / `tagged[c, n]`, and Tag-Erasure Soundness (`lemma_evaln_tagged_inv` / `lemma_evaln_tagged_fwd`).
- **`src/ontology.rs` (Verus-verified, Phase L4c):** Barry Jay v4.0 Ontology-driven typing kernel: concrete self-typing (`lemma_concrete_is_self_typed`), `lemma_bare_label_untyped`, `lemma_no_junk`, `lemma_app_sound`, `lemma_evaluation_preserves_typing`, sound core `Sg`/`Pf` ontology (`lemma_core_ontology_sound`, `lemma_pf_holds`, `lemma_unprovable_pf_uninhabited`), and executable `tp_apply_core` / `check_pf_guard`.
- **`src/proof.rs` (Verus-verified):** Linear-time memoized equational proof checker (`verify_proof`) with zero axioms/admits, supporting `Refl`, `Symm`, `Trans`, `Cong`, `AxiomInst`, `BetaReduce` (supporting `core::lam`/`core::let`/`ssa::let`), `ConstFold` (`arith` checked 64-bit arithmetic), `TreeReduce` (3-rule `Δ`), `TriageReduce` (Bader / Jay 2026 5-rule `▽` Triage Calculus — `DIALECT_TRIAGE`), and `CapReduce` (`DIALECT_CAP`: capability attenuation fusion, attenuation-load commutation, same/sub-slice load-after-store forwarding, cross-object store commutation, and dead-store-before-`secure_scrub` elimination).
- **`src/cap.rs` (Verus-verified, Phase L4):** Twizzler-inspired object-relative capability & FOT kernel (`CapHeap`, `CapPtr`, `FOTEntry`, `PERM_{READ,WRITE,EXEC,GRANT,SCRUB,ALL}`), monotonic attenuation (`attenuate`), generation-checked loads/stores (`cap_load`/`cap_store`), Foreign Object Table cross-object edges (`add_fot_edge`/`deref_fot`), and full-region `secure_scrub_region` (zeroes all words and bumps generation to invalidate stale aliases).
- **`src/dialect.rs`:** `TermBuilder`, `ProofBuilder`, starter `RuleBook` (`core`, `arith`, `ssa`, `cap`), `VerifiedRuleBook` (strict Axiom vs. Derived Theorem separation requiring `verify_proof`), `PfWitness` / `mint_pf_witness` (`verify_proof` as native jet for `Pf[J]`), `Comb` ↔ `TermPool` bridge, proof-producing evaluators (`eval_arith_with_proof`, `beta_step_with_proof`, `tree_eval_with_proof`, `triage_eval_with_proof`), pure `Δ` & `▽` combinators (`I`, `K`, `B`, `C`, `S`, `triage_fst_comb`, `triage_snd_comb`), `collect_term_refs` / `rewrite_term_refs` / `hash_scc_component` (Unison-style canonical SCC mutual-recursion hashing), `strata::val64` position-independent `Ref44` capability offset encoding + `StrataStore` FOT Merkle codecs (`encode_cap_strata`/`decode_cap_strata`), and `strata` `Val64` Merkle hashing + `STRATA01` wire serialization (`export_term_wire` / `import_term_wire` / `import_term_wire_bounded`).
- **`src/store.rs` (Phase L4d):** `LatticeStore<S>` backed by `slate::SlateDb` with indexed `CollationKey16` `scan_ave_range` lookups, `:term/dep` forward/reverse dependency graph (`get_term_deps`/`get_reverse_deps`), Unison-style immutable **Namespaces**, **Causals**, **Branches**, **3-way merge** (`merge_branch`), **Proof-Carrying Patches** (`Patch`/`apply_patch` enforcing verified equivalence proofs and transitively auto-propagating `TermNode::Ref` rewrites), `(term_hash, target_arch, opt_level)` compiled artifact caching, named bindings (`define_name`/`resolve_name`/`resolve_hash_prefix`), persisted rewrite rules (`put_rule`/`load_rules`), verified equivalence proofs (`put_verified_proof`), Datalog equivalence queries (`query_proved_eq`), and `Arboricx`-style portable proof-carrying `TermBundle` / `ProofCert` serialization (`export_bundle` / `import_bundle`) over bounded `STRATA01` wire payloads validated by `check_pool_wf` + `verify_proof`.
- **`src/egraph.rs` (Phase L2 + L4):** Proof-producing slotted/de-Bruijn `EGraph` with Nieuwenhuis-Oliveras proof-forest explanation (`explain`, `prove_equiv`), stratified equality saturation (`saturate_directed` for shrinking/lowering rules + `ConstFold`, `BetaReduce`, `TreeReduce`, `TriageReduce`, `CapReduce`, plus cost-filtered bounded structural/AC rounds in `simplify_and_verify` and general `saturate` / `saturate_with_budget` certified by `verify_proof`), dense `Vec`-backed classes with `FxHash`, inline `SmallChildren`/`SmallEnv`, `(dialect, op)` indexing, upward dirty-class propagation, and `slate`-backed relational e-matching (`materialize_slate_db` / `ematch_via_slate_query` for fresh snapshots and `sync_slate_db` / `ematch_via_slate_incremental` for persistent delta-synced caching) leveraging `slate::wcoj` Leapfrog Triejoin on cyclic patterns.
- **`src/lower.rs` (Phase L3 + L4):**
  - **Core λ-Calculus → Pure Tree Calculus (`Δ`) & 5-Rule Triage (`▽`):** Bracket abstraction (`lower_core_to_tree`, `denote_core_to_triage`) eliminating binders via combinators built strictly from `Δ` or `▽`, with machine-checked equivalence certificates (`lower_and_prove_core_app_equiv`), universal jet certification (`verify_jet_universal` minting `PfWitness`), and sample-checked denotation oracle (`verify_jet_against_triage`).
  - **Arith → SSA (`DIALECT_SSA`):** Linear ANF `OP_SSA_LET` register-chain lowering (`lower_arith_to_ssa_with_proof`) with complete `ProofPool` translation-validation proofs checked by `verify_proof` and deterministic `eval_ssa` execution.
  - **Capability-Checked Execution (`DIALECT_CAP`):** Deterministic interpreter (`eval_cap_expr`) running `DIALECT_CAP` + `DIALECT_ARITH` programs directly on `CapHeap`.
- **`src/syntax.rs` (Phase L4b + L4d):** S-expression reader (`read_sexps`), Flatt sets-of-scopes hygienic macro expander (`defmacro`), surface elaborator (`lam`, `let`, `pair`/`fst`/`snd`, `+`/`-`/`*`/`neg`, `Δ`/`tapp`, `▽`/`napp`/`triage`, `(match ... (leaf ...) ((stem u) ...) ((fork u v) ...))`, `(ref name|#hash)`, `#hash` prefix resolution, named defs, `?meta` vars), and `LatticeSession` supporting `(def)`, `(rule)`, `(prove)`, `(assert-eq)`, `(check-pred)`, `(prove-jet)`, `(branch)`, `(commit)`, and `(deps)`.

## Verification, Tests & Benchmarks

Verified with `verus --crate-type=lib src/lib.rs --triggers-mode silent` / `cargo verus verify` (zero `assume` / `admit` / `external_body` in `lattice` and `slate`):
- **`vstd`**: **2,357 verified, 0 errors**
- **`strata`**: **547 verified, 0 errors**
- **`slate`**: **369 verified, 0 errors**
- **`lattice`**: **193 verified, 0 errors**
- **Tests**: `cargo test --release` passes **29/29** (`l1_tests` 5/5, `l2_tests` 3/3, `l3_tests` 3/3, `l4_tests` 4/4, `l4b_tests` 4/4, `l4c_tests` 4/4, `l4d_tests` 6/6).

Measured in `--release` (`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`) via `lattice-bench`:

| Benchmark | Result |
|---|---|
| Raw Rust arithmetic baseline `((x+0)*1 + (y-y) + 7)` | **0.8 ns/op** |
| `verify_proof()` alone (9 proof steps) | **178.6 ns/op** (~19.8 ns/step) |
| `EGraph::simplify_and_verify` (`arith` + AC rules, 3 / 6 iters) | **15.53 µs/op** / **15.50 µs/op** *(50× / 998× faster)* |
| `ematch_via_slate_query` (fresh `SlateDb` per call) | **8.01 ms/op** |
| `ematch_via_slate_incremental` (cached `SlateDb`, 0-delta / +1 enode delta) | **6.87 µs/op** / **228.79 µs/op** *(1,166× / 35× faster)* |
| `lower_arith_to_ssa_with_proof` + `verify_proof` / `eval_ssa()` | **15.53 µs/op** / **314.2 ns/op** |
| `EGraph::simplify_and_verify` (`CapReduce` forwarding + atten) / `eval_cap_expr()` | **43.67 µs/op** / **260.9 ns/op** |
| Fast Option A `EGraph::prove_equiv` (`core fst(pair) == id`) | **3.65 µs/op** |
| `verify_jet_against_triage` (fast + 5-rule `▽` denotation oracle) | **9.87 µs/op** |
| Turner `{I,K,B,C,S}` `denote_core_to_triage` + DAG-memoized `triage_eval` (`compose K I ▽`) | **15.01 µs/op** |
| `export_term_wire` (12 nodes) / `import_term_wire_bounded` (914 B) | **36.65 µs/op** / **17.90 µs/op** |
| `TermBundle::from_bytes + import_bundle` (1,667 B w/ `ProofCert`, open DB / fresh DB) | **216.77 µs/op** / **9.50 ms/op** |

```bash
source "$HOME/.cargo/env"
# Pure-Rust Verus verification (zero axioms/admits):
verus --crate-type=lib src/lib.rs --triggers-mode silent
# Full workspace Cargo + Verus verification:
cargo verus verify
# Runtime integration tests (release):
cargo test --release
# Release benchmarks (opt-level=3, LTO=thin):
cargo run --release --manifest-path bench/Cargo.toml
```
