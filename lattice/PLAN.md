# LATTICE Roadmap — Verifying Multi-Dialect Compiler, E-Graph Proof Kernel & Self-Hosting Language

**LATTICE** is the language, proof-producing compiler, and computational layer built on top of [`strata`](../strata) (content-addressed `Val64` Merkle DAGs) and [`slate`](../slate) (ACID EAV/AVE/VAE Datalog + CAS blobs + MVCC).

## Architectural Thesis

1. **Core Semantics (`Val64`-Homoiconic Dialect Core + Optional `tree` (`Δ`) Dialect)**:
   - Every IR/AST node across every dialect is stored as an immutable, hash-consed, BLAKE3-addressed `strata` `Val64` record (`KIND_RECORD` with interned `Shape`), indexed and queried in `slate` (Unison-style codebase-as-database + Racket/Red-style homoiconicity).
   - The compiler IR follows **Pyrosome** (modular dependently-sorted equational dialects over explicit substitutions / slotted binders) + **MLIR** (composable dialects lowering incrementally across `core` → `anf/cps` → `scf/ssa` → `wasm`/`native`), while supporting Barry Jay's **Tree Calculus (`Δ`)** as a first-class embedded dialect for pure intensional reflection experiments.
2. **Trusted Equational Kernel (Verus-Verified)**:
   - A small Verus-verified proof-certificate checker (`Refl`, `Symm`, `Trans`, `Cong`, `AxiomInst`, `BetaReduce`, `TreeReduce`, `ConstFold`) checks equational derivations `lhs ≡ rhs` emitted by untrusted e-graphs, tactics, or self-hosted compiler passes.
3. **E-Graph + Datalog Unification (`egglog` on `slate`)**:
   - Congruence closure + e-matching powered by `slate`'s WCOJ (`src/wcoj.rs`) and semi-naive fixpoint engine (`src/rules.rs`), with slotted binders and proof-witness extraction.

---

## Phased Milestones (L1–L6)

Every milestone must pass `cargo verus verify` (zero `assume`/`admit`) and `cargo test` with zero warnings.

### Phase L1 — Dialect-Generic `Val64` Term Kernel & Verus Proof Checker *(Completed)*
- `src/term.rs`: Verus-verified flat acyclic `TermPool` (`Op`, `BVar`, `Meta`, `ConstI64`, `ConstSym`), capture-avoiding `shift_bvar`/`subst_bvar0`, `instantiate_meta`, hash-consing, and canonical `strata` `Val64` + BLAKE3 serialization.
- `src/proof.rs`: Verus-verified equational proof-certificate checker (`ProofPool`, `ProofStep`, `RuleBook`) with proved soundness (`verify_proof == Ok((lhs, rhs)) ==> spec_derivable_eq`) and verified Tree Calculus (`Δ`) + `arith` constant-folding reductions.
- `src/dialect.rs` + `src/store.rs`: Starter dialects (`core`, `arith`, `tree`) + `slate` persistence (`LatticeStore`) storing hashed terms, dialect specs, and verified proofs.

### Phase L2 — `slate`-Native Proof-Producing Slotted E-Graph (`egglog`) *(Completed)*
- Congruence closure (union-find with Nieuwenhuis-Oliveras proof-forest / `explain` tracking), slotted/de-Bruijn binder handling, dense `Vec`-backed classes with `FxHash`, inline `SmallChildren`/`SmallEnv`, `(dialect, op)` indexing, and upward dirty-class propagation in `rebuild()`.
- Stratified equality saturation: Stratum 0 (`saturate_directed`) runs shrinking/lowering rules + built-in reductions (`ConstFold`, `BetaReduce`, `TreeReduce`, `TriageReduce`, `CapReduce`) to fixed point; Stratum 1 runs cost-filtered bounded structural/AC rounds (`comm`/`assoc`) in `simplify_and_verify`.
- `slate`-backed relational e-matching (`materialize_slate_db` / `ematch_via_slate_query` and persistent incremental delta sync `sync_slate_db` / `ematch_via_slate_incremental`) compiling cyclic multi-join patterns onto `slate::wcoj` Leapfrog Triejoin, plus minimal proof-certificate extraction verified by L1 (`verify_proof`).

### Phase L3 — Pyrosome-Style Modular Dialect Verification & Lowering Targets *(Completed)*
- Composable dialect definitions & lowering passes (`core` → pure Tree Calculus `Δ` via bracket abstraction `{I, K, S}`, and `arith` → linear ANF `ssa` register chains), with complete translation-validation proof certificates verified by `verify_proof`.

### Phase L4 — Twizzler Capability Dialect (`cap`) & Surface Macro/Dialect Tower *(Completed)*
- **L4a *(Completed)*:** Twizzler-style object-relative capability/FOT kernel (`src/cap.rs`), `DIALECT_CAP` + `ProofStep::CapReduce` (`attenuation` fusion, read-only slice load-after-store forwarding, cross-object commutation, dead-store-before-`secure_scrub` elimination), `strata::val64::Ref44` capability offset & FOT Merkle codecs, e-graph optimization, and `eval_cap_expr`.
- **L4b *(Completed)*:** Programmable homoiconic S-expression reader (`src/syntax.rs`), Flatt sets-of-scopes hygienic macros (`defmacro`), Unison `#hash` & named bindings (`LatticeStore`), `(def)`/`(rule)`/`(prove)`/`(assert-eq)`/`(check-pred)`/`(prove-jet)` forms, 5-rule Triage Calculus (`▽`, `DIALECT_TRIAGE`, `TriageReduce`, Turner `{I, K, B, C, S}` abstraction, DAG-memoized evaluation, `(match)` over Leaf/Stem/Fork, and `verify_jet_against_triage` oracle), plus `Arboricx`-style portable proof-carrying `TermBundle` / `ProofCert` over `STRATA01` with Verus-verified `check_pool_wf`.
- **Benchmarks (`lattice/bench/`):** Release (`opt-level = 3`, `lto = "thin"`) suite benchmarking `EGraph::simplify_and_verify`, `verify_proof`, `DIALECT_SSA` lowering/exec, `DIALECT_CAP` optimization/exec, Option A fast path vs. 5-rule `▽` Triage oracle, and `STRATA01` / `TermBundle` roundtrips.

### Phase L5 — Self-Hosting Bootstrap & Native Machine Code Backends
- Self-host the reader, macro expander, e-graph engine, and WASM/`aarch64`/`x86_64` lowering dialects in the language itself, with Verus-checked translation-validation certificates stored in `slate`.

### Phase L6 — DBOS Effect Runtime & Multi-Node Dynamic Consensus
- `dbos` effect dialect (`TxRead`, `TxWrite`, `Spawn`, `Await`, `CapCheck`) compiled onto `slate` `GroupCommitDb`, plus `STRATA01` hash-sync + dynamic consensus over `slate` WAL epochs.
