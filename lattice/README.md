# LATTICE — Formally Verified Homoiconic Dialect Kernel, Proof-Producing E-Graph, and Multi-Dialect Compiler

`lattice` is an experimental, formally verified compiler/IR substrate built on **`strata`** (canonical BLAKE3 Merkle DAGs + `STRATA01` wire format) and **`slate`** (embedded Datalog / WCOJ relational store).

## Architecture

- **`src/term.rs` (Verus-verified):** Hash-consed `TermPool` DAG with explicit de Bruijn indices (`BVar`), metavariables (`Meta`), and arbitrary binder-aware `Op { dialect, op, bind_mask, args }` nodes. Includes verified structural equality (`terms_struct_eq`), binder shifting (`shift_bvar`), and capture-avoiding substitution (`subst_bvar`), plus pattern instantiation checking (`matches_inst`).
- **`src/proof.rs` (Verus-verified):** Linear-time memoized equational proof checker (`verify_proof`) with zero axioms/admits, supporting `Refl`, `Symm`, `Trans`, `Cong`, `AxiomInst`, `BetaReduce` (supporting `core::lam`/`core::let`/`ssa::let`), `ConstFold` (`arith` checked 64-bit arithmetic), and `TreeReduce` (Barry Jay's 3-rule `Δ` Tree Calculus).
- **`src/dialect.rs`:** `TermBuilder`, `ProofBuilder`, starter `RuleBook` (`core`, `arith`, `ssa`), proof-producing evaluators (`eval_arith_with_proof`, `beta_step_with_proof`, `tree_eval_with_proof`), pure `Δ` combinators (`I`, `K`, `B`, `S`), and `strata` `Val64` Merkle hashing + `STRATA01` wire serialization (`export_term_wire` / `import_term_wire`).
- **`src/store.rs`:** `LatticeStore<S>` backed by `slate::SlateDb`, storing content-addressed terms, verified equivalence proofs (`put_verified_proof`), and Datalog equivalence queries (`query_proved_eq`).
- **`src/egraph.rs` (Phase L2):** Proof-producing slotted/de-Bruijn `EGraph` with Nieuwenhuis-Oliveras proof-forest explanation (`explain`), bounded equality saturation (`saturate_with_budget`) combining `RuleBook` axioms with `ConstFold`, `BetaReduce`, and `TreeReduce`, `simplify_and_verify` (certified by `verify_proof`), and `slate`-backed relational e-matching (`materialize_slate_db` / `ematch_via_slate_query`) leveraging `slate::wcoj` Leapfrog Triejoin on cyclic patterns.
- **`src/lower.rs` (Phase L3):**
  - **Core λ-Calculus → Pure Tree Calculus (`Δ`):** Bracket abstraction (`lower_core_to_tree`) eliminating binders via `{I, K, S}` built strictly from `Δ` (`OP_TREE_LEAF`), with machine-checked equivalence certificates (`lower_and_prove_core_app_equiv`).
  - **Arith → SSA (`DIALECT_SSA`):** Linear ANF `OP_SSA_LET` register-chain lowering (`lower_arith_to_ssa_with_proof`) with complete `ProofPool` translation-validation proofs checked by `verify_proof` and deterministic `eval_ssa` execution.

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
