# LATTICE Roadmap — Verified Tree-Calculus Proof Assistant, Multi-Arch Compiler & Unison-Style Runtime

**LATTICE** is the language, proof assistant, proof-producing multi-architecture compiler, and content-addressed runtime built on top of [`strata`](../strata) (content-addressed `Val64` Merkle DAGs) and [`slate`](../slate) (ACID EAV/AVE/VAE Datalog + CAS blobs + MVCC).

See [`ARCHITECTURE.md`](ARCHITECTURE.md) for the full v2 core theory, Verus kernel specification, Ontology-as-VCS schema, and RVSDG/MachIR compiler pipeline.

## Architectural Thesis

1. **Canonical Core Semantics (Big-Step CBV 5-Rule Triage Calculus + Ontologies):**
   - Pure big-step call-by-value **5-rule Triage Calculus** (`Lf`, `Sm`, `Fk`, with Bader / Jay 2026 `S`-rule `△ (△ x) y z ⟶ x z (y z)`) is the single canonical semantic core.
   - Following Barry Jay's *Typing Rules Become Programs in Tree Calculus* (v4.0), concrete trees are **self-typed** (`c : c`), abstract types are **labels** (`label[n] = S2[K, K1 n]`) declared by an **Ontology `O`**, and tagged values (`tagged[f, n] = f ∘ label[n]`) are computationally transparent (`label[n] @ u ==> u`) and erasable at compile time. Type inference (`infer O`) and type application (`tp O`) are themselves tree-calculus programs with Verus-proved `evaluation_preserves_typing`.
2. **Trusted Proof Assistant Kernel (`Pf[J]` + Verus `verify_proof` Jet):**
   - Extensional identities `f =_A g` become first-class abstract proof types `Pf[J]` in `O`, composing into intuitionistic logic over verified judgments.
   - `lattice`'s Verus-verified linear-time proof-certificate checker (`verify_proof`) serves as the **trusted native jet** for `Pf[J]`'s guard, enforcing a strict boundary between trusted kernel axioms and derived theorems.
3. **Ontology-as-VCS (`TermNode::Ref` + Unison-Style Codebase on `slate`):**
   - Every term, type, and proof is stored as an immutable, hash-consed, BLAKE3-addressed `strata` `Val64` DAG with first-class hash references (`TermNode::Ref`) and SCC mutual-recursion hashing (`TermNode::CycleRef`).
   - Immutable **Namespaces** (encoding the active Ontology `O`), **Causals**, **Branches**, and **Proof-Carrying Patches** (`old_hash -> new_hash` backed by `Pf[old =_A new]`) live natively in `slate`.
4. **Multi-Arch Native Compilation (`pe` + `OptimiseL` + RVSDG + E-Graph + MachIR):**
   - Intensional partial evaluation (`pe`, typed by `OptimiseL` with typed Futamura projections) and tag erasure lower `Core + Jets + DIALECT_CAP + Ability` into a hierarchical acyclic **RVSDG**, optimized by our `slate`-backed proof-producing `EGraph` (`egglog` + `wcoj`) and lowered via declarative target dialects to `wasm32`, `aarch64`, `x86_64`, and `riscv64` (cached in `slate` by `(term_hash, target_arch)`).

---

## Phased Milestones (L1–L6)

Every milestone must pass `cargo verus verify` (zero `assume`/`admit`), `cargo test --release` with zero warnings in `lattice`, and release benchmarks (`lattice/bench`).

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

### Phase L4 — Capability Dialect, Surface Tower, Core Theory & Unison VCS
- **L4a *(Completed)*:** Twizzler-style object-relative capability/FOT kernel (`src/cap.rs`), `DIALECT_CAP` + `ProofStep::CapReduce` (`attenuation` fusion, read-only slice load-after-store forwarding, cross-object commutation, dead-store-before-`secure_scrub` elimination), `strata::val64::Ref44` capability offset & FOT Merkle codecs, e-graph optimization, and `eval_cap_expr`.
- **L4b *(Completed)*:** Programmable homoiconic S-expression reader (`src/syntax.rs`), Flatt sets-of-scopes hygienic macros (`defmacro`), Unison `#hash` & named bindings (`LatticeStore`), `(def)`/`(rule)`/`(prove)`/`(assert-eq)`/`(check-pred)`/`(prove-jet)` forms, initial 5-rule Triage Calculus (`▽`, `DIALECT_TRIAGE`, `TriageReduce`, Turner `{I, K, B, C, S}` abstraction, DAG-memoized evaluation, `(match)` over Leaf/Stem/Fork, and `verify_jet_against_triage`), portable proof-carrying `TermBundle` / `ProofCert` over `STRATA01`, and `LTO = thin` release benchmarks (`lattice/bench/`).
- **L4c *(Completed)* — Core Theory Consolidation & Verus Ontology Kernel:**
  - **CRITICAL:** Fixed `TriageReduce` Rule 2 (`S`) from `(y z) (x z)` to `(x z) (y z)` across `src/proof.rs`, `src/dialect.rs`, `src/egraph.rs`, `src/lower.rs`, and tests, matching both Bader's Triage Calculus and Barry Jay's 2026 `typing-rules-as-programs`.
  - Removed duplicate dialect/op constants in `src/term.rs` and added Verus-verified big-step CBV 5-rule Triage Calculus (`src/tree_core.rs`: `Comb`, `spec_evaln_opt`, `lemma_eval_deterministic`, `run_tree`, `lemma_label_app`, `lemma_evaln_tagged_inv` / `lemma_evaln_tagged_fwd`).
  - Implemented and Verus-verified Ontology-driven typing (`src/ontology.rs`: `lemma_concrete_is_self_typed`, `lemma_bare_label_untyped`, `lemma_no_junk`, `lemma_app_sound`, `lemma_evaluation_preserves_typing`, `lemma_core_ontology_sound`, `lemma_pf_holds`, `lemma_unprovable_pf_uninhabited`, `tp_apply_core`, `check_pf_guard`).
  - Wired Verus-verified `verify_proof` as the native jet for `Pf[J]` (`mint_pf_witness`), added `VerifiedRuleBook` enforcing Axiom vs. Derived Theorem separation, and added universal jet certification (`verify_jet_universal`).
- **L4d *(Completed)* — Unison-Style VCS & `TermNode::Ref` on `slate`:**
  - Added Verus-verified `TermNode::Ref { hash_idx }` and `TermNode::CycleRef { member_idx }` (plus `TermPool::hashes` and hash-value equality across pools) to `src/term.rs`, `STRATA01` wire codecs, `EGraph` + `slate` relational e-matching, `TermBundle` serialization, `collect_term_refs`/`rewrite_term_refs`, and Unison-style canonical SCC mutual-recursion hashing (`hash_scc_component`/`put_scc`).
  - Built immutable **Namespaces**, **Causals**, **Branches**, **3-way branch merge** (`merge_branch` with LCA discovery and conflict reporting), **Proof-Carrying Patches** (`Patch`/`apply_patch` rejecting unproved edits when `require_verified_proof = true` and transitively auto-propagating `TermNode::Ref` rewrites), and `(term_hash, target_arch, opt_level)` compiled artifact caching in `LatticeStore`.
  - Upgraded `LatticeStore` lookups (`find_term_eid`, `resolve_name`, `resolve_hash_prefix`, `query_proved_eq`, `get_reverse_deps`) to indexed `slate` `CollationKey16` `scan_ave_range` queries, tracked `:term/dep` edges on `put_term`, and wired `(ref name|#hash)`, `(branch)`, `(commit)`, and `(deps)` into `LatticeSession` (`tests/l4d_tests.rs`).

### Phase L5 — Multi-Architecture Compiler, Tiered Runtime & Self-Hosting
- **L5a *(Next)* — RVSDG Middle-End, Tag Erasure & `wasm32` Backend:**
  - Implement `pe` (intensional partial evaluation, typed by `OptimiseL` with Futamura projections) and verified tag erasure (`tagged[f, n] -> f`).
  - Add `DIALECT_RVSDG` (`Gamma`, `Theta`, `Lambda`, `Apply`, linear `DIALECT_CAP` state tokens) optimized by `EGraph`, plus `DIALECT_WASM` lowering, thin `wasm32` emitter, and `(term_hash, wasm32)` caching in `slate` differentially tested against `run_tree`.
- **L5b — Native Multi-Arch Backends (`aarch64`, `x86_64`, `riscv64`), Tiered Runtime & Self-Hosting:**
  - Add `DIALECT_MACHIR`, declarative ISLE-style instruction-selection `RuleBook`s per target, shared SSA register allocation, and thin binary emitters.
  - Build Tier-0 tree/bytecode VM + Tier-1 `(term_hash, target_arch)` native JIT/AOT cache benchmarked against raw Rust (`lattice/bench`).
  - Self-host the S-expression reader, macro expander, and `pe`/Futamura specializer inside `lattice` itself with Verus-checked translation-validation certificates stored in `slate`.

### Phase L6 — `Ability` Dialect, DBOS Effect Runtime & Distributed Hash-Sync
- Add `DIALECT_ABILITY` (algebraic effects lowered via evidence-passing for tail-resumptive effects and delimited continuations for general effects), implementing DBOS (`TxRead`, `TxWrite`, `Spawn`, `Await`, `CapCheck`) as standard abilities over `slate::GroupCommitDb`.
- Implement `STRATA01` hash-sync + dynamic consensus over `slate` WAL epochs for Unison-style distributed closure execution inside `DIALECT_CAP` sandboxes.
