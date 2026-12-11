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

## Verification & Tests

```bash
source "$HOME/.cargo/env"
# Pure-Rust Verus verification (zero axioms/admits):
verus --crate-type=lib --cfg verus_only src/lib.rs --triggers-mode silent
# Full workspace Cargo + Verus verification:
cargo verus verify
# Runtime integration tests (release):
cargo test --release
```
