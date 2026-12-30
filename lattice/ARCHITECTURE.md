# LATTICE v2 Core Architecture & Migration Plan

> **Goal:** Evolve `lattice` (built on `strata` + `slate`) into a formally verified, multi-architecture compiler, proof assistant, Unison-style content-addressed VCS, and distributed runtime grounded in **Tree Calculus** and Barry Jay's *Typing Rules Become Programs in Tree Calculus* (v4.0).

---

## 1. Architectural Thesis

Four ideas reinforce each other when unified on a single Verus-verified substrate:

1. **One Core Calculus & One Typing/Logic Mechanism (Tree Calculus + Ontologies):**
   - Pure big-step call-by-value Tree Calculus (`Lf`, `Sm`, `Fk`) serves as the single canonical semantic core.
   - Concrete (label-free) trees are **self-typed** (`c : c`). Abstract types are **labels** (`label[n] = S2[K, K1 n]`) declared by an **Ontology `O`** mapping a type name `n` (any tree, including a content-addressed BLAKE3 hash) to a `(guard, eliminator)` pair.
   - Type inference (`infer O`) and type application (`tp O`, written `#`) are regular tree-calculus programs (`infer : infer`), with `evaluation_preserves_typing` proved **once** in Verus for any sound ontology `O`.
   - Tagged values (`tagged[f, n] = f ∘ label[n]`) are **computationally transparent** (`label[n] @ u ==> u`), so all type tags erase cleanly to zero runtime overhead during native compilation.
2. **Proof Assistant Without an External Logic Layer (`Pf[J]` + Verus `verify_proof` Jet):**
   - Extensional identities `f =_A g` become first-class abstract types `Pf[J]` in `O`. A proof value is `tagged[sg c, Fk pf_nm J]`, where `Pf[J]`'s guard runs a certificate checker on `c`.
   - `lattice`'s existing Verus-verified [`verify_proof`](src/proof.rs) becomes the **trusted native jet** for `Pf[J]`'s certificate checker—preserving our fast linear-time Verus kernel while embedding it cleanly inside a sound intuitionistic logic over `Pf[J]` atoms (with no untrusted user axioms).
3. **Ontology = Unison-Style Content-Addressed VCS (`slate` + `strata`):**
   - Extending `TermPool` with first-class hash references (`TermNode::Ref`) and SCC mutual-recursion hashing turns `LatticeStore` into a true Unison-style codebase: immutable Namespace trees, Causal commits, Branches, and **Proof-Carrying Patches** (`old_hash -> new_hash` backed by `Pf[old =_A new]`).
   - A Causal commit *is* a versioned, content-addressed Ontology `O`.
4. **Multi-Architecture Native Compilation (`pe` + `OptimiseL` + RVSDG + E-Graph + MachIR):**
   - Compiler passes are instances of the abstract type `OptimiseL` (semantic-preserving optimisers), supporting typed partial evaluation (`pe`) and the 1st/2nd/3rd Futamura projections (`typed_spec`, `cogen`) at the tree level.
   - To emit fast native code across `wasm32`, `aarch64`, `x86_64`, and `riscv64`, specialized/tag-erased trees + verified primitive jets (`i64`, `f64`, SIMD, `DIALECT_CAP`, `Ability`) lower into a hierarchical acyclic **RVSDG** (fitting `TermPool` and `EGraph` natively), undergo equality saturation and ISLE-style target instruction selection, and emit machine code cached in `slate` by `(term_hash, target_arch)`.

---

## 2. Pillar 1: Core Theory & Verus-Verified Kernel

### 2.1 Unifying the Tree Core & Critical `S`-Rule Fix
Currently `lattice` has two overlapping tree calculi (`DIALECT_TREE` 3-rule `Δ` and `DIALECT_TRIAGE` 5-rule `▽`) and stale duplicate dialect/op constants in `src/term.rs` (`L9-L24`) that diverge from `src/proof.rs` (`L12-L51`).

> **CRITICAL BUG / SPEC FIX (`S`-rule argument order):**
> Both Johannes Bader's Triage Calculus (`treecalcul.us/specification`) and Barry Jay's 2026 `typing-rules-as-programs` (`tree.v`) define Rule 2 (`S`) as:
> ```text
> △ (△ x) y z ⟶ x z (y z)        (in tree.v: Fk (Sm g) f @ v2 ==> (g @ v2) @ (f @ v2))
> ```
> Current `lattice` (`src/proof.rs::spec_triage_reduce_valid`, `src/dialect.rs`, `src/egraph.rs`, `src/lower.rs`, and `tests/l4b_tests.rs`) mistakenly carried over the swapped `(y z) (x z)` order from Jay's 2021 3-rule book. Fixing Rule 2 to `(x z) (y z)`—and updating all combinator builders (`triage_s`, `B`/`C`/`S` bracket abstraction, `EGraph`, and `TriageReduce`)—is a **mandatory prerequisite** in Phase L4c so `lattice` matches both Bader's Triage Calculus and `typing-rules-as-programs` identically.

**Target Core (`src/tree_core.rs`, Verus-verified):**
- Deduplicate dialect/op constants into a single canonical module (`src/dialect_ids.rs` or `src/term.rs`).
- Standardize the semantic core on big-step CBV **5-rule Triage Calculus** (`Combination = Lf | Sm(u32) | Fk(u32, u32)` stored in flat hash-consed `TermPool` / `TreePool` nodes):
  - **Value vs. Expression encoding:** In expression position, `Sm v` represents an already-evaluated value `v` (`eval (Sm v) v`), while `Fk e1 e2` represents eager left-then-right CBV application.
  - **Application notation:** `f @ u` denotes `Fk (Sm f) (Sm u)` (applying value `f` to value `u`), and `d @r u` denotes `Fk d (Sm u)` (applying unevaluated expression `d` to value `u`).
  - Reduction rules in height-indexed big-step relation `evaln(k, e, v)`:
    - `Lf @ v2 ==> Sm v2`
    - `Sm v1 @ v2 ==> Fk v1 v2`
    - `Fk Lf v1 @ v2 ==> v1` (`K`: `△ △ y z ⟶ y`)
    - `Fk (Sm g) f @ v2 ==> (g @ v2) @ (f @ v2)` (`S`: `△ (△ x) y z ⟶ x z (y z)`)
    - `Fk (Fk f0 f1) f2 @ Lf ==> f0` (triage leaf: `△ (△ w x) y △ ⟶ w`)
    - `Fk (Fk f0 f1) f2 @ Sm x ==> f1 @ x` (triage stem: `△ (△ w x) y (△ u) ⟶ x u`)
    - `Fk (Fk f0 f1) f2 @ Fk x y ==> (f2 @ x) @ y` (triage fork: `△ (△ w x) y (△ u v) ⟶ y u v`)
- **Verus Theorems to Prove (zero `assume`/`admit`):**
  1. `eval_deterministic`: `evaln(k1, e, v1) && evaln(k2, e, v2) ==> v1 == v2`.
  2. `run_sound`: fuel-bounded exec evaluator `run_tree(fuel, e) == Some(v) ==> exists k. evaln(k, e, v)`.
  3. `label_app` & `evaln_tagged_inv`: `label[n] @ u ==> u` and `evaln(k, tagged[c, n] @ u, w) ==> exists j < k. evaln(j, c @ u, w)` (proves tag erasure soundness!).

### 2.2 Ontology-Driven Typing (`src/ontology.rs`, Verus-verified)
Mirroring `typing.v` and `soundness.v` from `typing-rules-as-programs`:
- `label[n] = S2[K, K1 n]` (bare labels are untyped; `no_runtime_label`).
- `tagged[f, n] = f ∘ label[n]`.
- An ontology `O` answers `O @ n @ tp ==> Sm (guard, elim)`.
- **Soundness predicate (`spec_ontology_sound(O)`):**
  - Every declaration `D` returned by `O` satisfies `spec_decl_sound(O, n, D)`: whenever `guard @ C ==> K`, `elim @ n @ tp @ U ==> Sm V`, `c : C`, `v : U`, and `evaln(k, c @ v, w)` (assuming `app_sound_upto(k)`), then `w : V`.
- **Core Verus Theorem:**
  - `evaluation_preserves_typing`: under any sound ontology `O`, if `infer_expression(O, e) ==> Sm T` and `eval(e, v)`, then `infer(O, v) ==> Sm T` (and `v` is never a bare label).
- Built-in verified ontology entries (each proved `spec_decl_sound` once in Verus):
  - `Fun(U, V)` (abstract function types + recursion `Z`),
  - `Sg(c)` (raw singleton carrier for proof certificates),
  - `Pf(J)` (proof types for judgments `J`),
  - `OptimiseL` (sound semantic-preserving optimisers),
  - Primitive Jet types (`I64`, `F64`, `Cap(obj, span, perms)`, `Ability(sig)`).

### 2.3 Proof Assistant: `Pf[J]` + Verus `verify_proof` as Native Jet
- **Strict Axiom / Theorem Separation:**
  - Today [`RuleBook`](src/proof.rs) trusts any user-added `(rule ...)` as an `AxiomInst`.
  - In v2, the Verus kernel **only trusts** built-in reduction rules (`TreeReduce`, `BetaReduce`, `ConstFold`, `CapReduce`), structural induction over finite tree shapes (`Leaf | Stem(x) | Fork(x, y)`), and `Pf` introduction rules.
  - A user `(rule ...)` is only admitted to the active `RuleBook` / `EGraph` once accompanied by a verified `Pf[lhs =_A rhs]` certificate (a *derived theorem*, never an unverified axiom).
- **Universal Jet Soundness (replacing sample testing):**
  - Replace pointwise `sample_triage_args` testing in [`verify_jet_against_triage`](src/lower.rs) with universal `Pf[jet =_A spec]` proofs (proved via structural induction or symbolic congruence in `verify_proof` and cached in `slate`).
- **Incremental Logic Extension:**
  - Start with intuitionistic propositional logic (`Fun`, `Pair`, `Sum`, `Bot`) over extensional identities `f =_A g` (matching v4.0's `combined_ontology_sound` and `bot_not_derivable`).
  - Extend `Pf[J]`'s judgment grammar in `verify_proof` to support universal quantification `∀x:A. P(x)` and structural tree induction without changing `infer` or `tp`.

---

## 3. Pillar 2: Ontology-as-VCS (Unison-Style Codebase on `slate`)

### 3.1 First-Class Hash References & SCC Mutual Recursion
Currently [`syntax.rs`](src/syntax.rs) inlines the full AST of any referenced `(def ...)` into the caller's `TermPool` before hashing.

**Upgrade `TermNode` (`src/term.rs`):**
- Add `TermNode::Ref { hash_idx: u32 }` (pointing into a side table `hashes: Vec<[u8; 32]>` on `TermPool`) and `TermNode::CycleRef { member_idx: u32 }` for strongly connected components (mutual recursion).
- Canonical hashing (Unison-style):
  1. Single non-recursive definition: BLAKE3 hash of its canonical `STRATA01` tree with `Ref` hashes preserved (not expanded).
  2. Mutually recursive SCC `{d_0, ..., d_{k-1}}`: sort members canonically by structure, replace intra-SCC refs with `CycleRef(i)`, hash the SCC tuple to `scc_hash`, and address member `i` by `BLAKE3(scc_hash || i)`.
- **Payoff:** Zero AST duplication, instant reverse-dependency queries (`:term/deps`), and minimal `TermBundle` diffs.

### 3.2 Immutable Namespaces, Causals, Branches & Proof-Carrying Patches (`src/store.rs`)
Replace the flat mutable `:name/sym` table in [`LatticeStore`](src/store.rs) with a content-addressed VCS schema on `slate`:

| Entity | Attributes in `slate::SlateDb` | Role |
|---|---|---|
| **Term / Type / Proof** | `:term/hash` (unique), `:term/wire`, `:term/type-hash`, `:term/deps` (`Many` Ref), `:term/kind` | Immutable content-addressed ASTs, types, and `Pf` certificates |
| **Namespace** | `:ns/hash` (unique), `:ns/terms` (`name -> term_hash`), `:ns/types` (`name -> type_decl_hash`), `:ns/children` (`segment -> ns_hash`) | Immutable hierarchical namespace tree (also encodes the active Ontology `O`!) |
| **Patch** | `:patch/hash` (unique), `:patch/edits` (`old_hash -> new_hash`), `:patch/proofs` (`old_hash -> pf_hash`) | Structured refactoring; edits carrying `Pf[old =_A new]` allow **verified auto-propagation** across dependents |
| **Causal** | `:causal/hash` (unique), `:causal/ns` (Ref), `:causal/parents` (`Many` Ref), `:causal/patch` (Ref), `:causal/msg` | Immutable VCS commit DAG (analogous to Git commit / Unison Causal) |
| **Branch** | `:branch/name` (unique), `:branch/head` (`causal_hash`) | Mutable pointer (`main`, `dev`, etc.) updated atomically via `slate` MVCC transactions |
| **Artifact Cache** | `:cache/key` (`(term_hash, target_arch, opt_level)`), `:cache/code` (CAS blob), `:cache/proof` (`pf_hash`) | Memoized compiled machine code + translation-validation certificates |

### 3.3 Indexed `slate` Lookups
Replace the linear `scan_ave_attr` loops in `find_term_eid`, `resolve_name`, `resolve_hash_prefix`, and `query_proved_eq` ([`src/store.rs`](src/store.rs)) with `slate`'s indexed AVE point lookups and `LongKeyIndex` prefix scans so codebase operations stay $O(\log N)$ at scale.

---

## 4. Pillar 3: Multi-Architecture Compiler Infrastructure

Naive tree-calculus reduction cannot compete with native machine code. `lattice` achieves native speed across architectures by separating **semantic truth** (Tree Calculus + `O`) from **execution representation** (Jets + RVSDG + MachIR), bridged by `OptimiseL` and `Pf` certificates.

```text
Surface Syntax (Hygienic S-exprs, Macros, Abilities, Proof Tactics)
   │  1. Elaborate -> TermPool (with TermNode::Ref)
   │  2. Type & Proof Check via `infer O` + Verus `verify_proof` jet
   ▼
Core Tree + Jets (Content-addressed canonical IR)
   │  3. Intensional Partial Evaluation (`pe` / Futamura specialization)
   │  4. Tag Erasure (`tagged[f, n]` -> `f`, justified by `evaln_tagged_inv`)
   │  5. Closure Conversion, Unboxing & Jet Recognition
   ▼
RVSDG + Capability/Effect State Tokens    ◄── E-Graph (`EGraph::simplify_and_verify`)
   │  • Hierarchical acyclic DAG (fits TermPool & EGraph natively!)
   │  • Regions: `Gamma` (branch), `Theta` (loop), `Lambda` (fn/closure)
   │  • Linear state edges: `DIALECT_CAP` memory + `Ability` effect tokens
   │  6. Target Lowering via ISLE-style `RuleBook` dialects (`arch::*`)
   ▼
MachIR (Virtual-Register SSA + Calling Conventions)
   │  • Targets: `wasm32` (first), `aarch64`, `x86_64`, `riscv64`
   │  7. Shared Register Allocator (linear-scan / SSA regalloc)
   │  8. Thin Per-Arch Binary Emitter + Translation-Validation Cert
   ▼
Native / WASM Code (cached in `slate` by `(term_hash, target_arch)`)
```

### Key Compiler Design Decisions
1. **Why RVSDG over CFG-SSA:**
   - Standard CFG-SSA is cyclic and awkward for equality saturation and Verus acyclicity invariants.
   - **RVSDG** (Regionalized Value State Dependence Graph) is strictly hierarchical and acyclic: `Gamma` (branches), `Theta` (loops), `Lambda` (functions), and `Apply` nodes are regular `TermNode::Op` nodes inside `TermPool`!
   - `EGraph` equality saturation (loop-invariant code motion, algebraic simplification, `CapReduce` load forwarding & dead-store-before-`secure_scrub`, deforestation) runs directly on RVSDG.
2. **Retargetability via Target Dialects:**
   - Each backend (`DIALECT_WASM`, `DIALECT_AARCH64`, `DIALECT_X86_64`, `DIALECT_RISCV64`) is just a dialect in `TermPool` + an instruction-selection `RuleBook` run by `EGraph`.
   - Register allocation is shared across native targets; only the final instruction encoder/ABI lowering is per-architecture, keeping the target-specific code small and auditable.
3. **Verified Compilation Spectrum:**
   - **High-assurance passes** (algebraic/cap/SSA/RVSDG rewrites, jet specialization): emit `ProofPool` certificates checked by Verus `verify_proof`.
   - **Low-level backend passes** (regalloc, binary emission): verified via structured invariant checks + differential testing against the canonical big-step tree interpreter (`run_tree`).

---

## 5. Pillar 4: Unison-Style Runtime & Algebraic Effects

1. **First-Class Algebraic Effects (`DIALECT_ABILITY`):**
   - Represent Unison-style abilities (`Perform(ability, op, args)`, `Handle(body, handler)`) as a first-class dialect lowered via **evidence-passing** (for tail-resumptive effects like `State`, `Reader`, `Cap`, `Tx` — zero heap/stack-switching overhead) or **delimited continuations / segmented stacks** (for general `Async`, `Yield`, `Choice`).
   - Phase L6's DBOS primitives (`TxRead`, `TxWrite`, `Spawn`, `Await`, `CapCheck`) become standard abilities over `slate::GroupCommitDb` rather than special-cased compiler intrinsics.
2. **Two-Tier Execution Engine:**
   - **Tier 0 (Tree/Bytecode VM):** Fast direct interpreter for REPL sessions, macro expansion, `infer O`, proof tactics, and cold functions just fetched by hash.
   - **Tier 1 (Cached AOT/JIT Native/WASM):** Compiles hot or requested `(term_hash, target_arch)` closures through `RVSDG → MachIR` and caches the binary + certificate in `slate`.
3. **Hash-Addressed Distributed Execution (`STRATA01` Sync):**
   - Shipping a closure or job to another node transmits only its root BLAKE3 hash (and optional `TermBundle`).
   - The receiving node checks `slate` for missing `:term/deps` hashes, pulls them over bounded `STRATA01` frames, validates `check_pool_wf` + `Pf` certificates, and executes inside a `DIALECT_CAP`-sandboxed `CapHeap`.

---

## 6. Phased Migration Plan (from Current `lattice` `660c697`)

Every milestone must pass `cargo verus verify` (zero `assume`/`admit`), `cargo test --release` (zero warnings in `lattice`), and release benchmarks (`lattice/bench`).

### Phase L4c — Core Theory Consolidation & Verus Ontology Kernel *(Next)*
- **Files:** `src/term.rs`, `src/tree_core.rs` *(new)*, `src/ontology.rs` *(new)*, `src/proof.rs`, `src/dialect.rs`, `src/egraph.rs`, `src/lower.rs`, `tests/l4b_tests.rs`, `tests/l4c_tests.rs` *(new)*.
- **Deliverables:**
  1. **CRITICAL:** Fix `TriageReduce` Rule 2 (`S`) from `(y z) (x z)` to `(x z) (y z)` across `src/proof.rs`, `src/dialect.rs`, `src/egraph.rs`, `src/lower.rs`, and tests, matching both Bader's Triage Calculus and Barry Jay's 2026 `typing-rules-as-programs`.
  2. Remove duplicate dialect/op constants in `src/term.rs`; unify `DIALECT_TREE` + `DIALECT_TRIAGE` around canonical big-step CBV 5-rule Triage Calculus (`Lf`, `Sm`, `Fk`).
  3. Implement and **Verus-verify** `evaln`, `eval_deterministic`, `run_tree` (`run_sound`), `label`/`tagged`, `evaln_tagged_inv`, `infer`, `tp`, and `evaluation_preserves_typing` for sound ontologies.
  4. Wire Verus-verified `verify_proof` as the native jet for `Pf[J]`'s certificate checker; enforce **Axiom vs. Derived Theorem** separation on `RuleBook`.
  5. Upgrade `verify_jet_against_triage` to check universal `Pf` proofs (keeping sample-based quick-check as an optional fuzz helper).

### Phase L4d — Unison-Style VCS & `TermNode::Ref` on `slate`
- **Files:** `src/term.rs`, `src/dialect.rs`, `src/store.rs`, `src/syntax.rs`, `tests/l4d_tests.rs` *(new)*.
- **Deliverables:**
  1. Add `TermNode::Ref` + `TermNode::CycleRef` (SCC mutual-recursion hashing) to `TermPool` and `STRATA01` wire codecs.
  2. Implement immutable **Namespaces**, **Causals**, **Branches**, and **Proof-Carrying Patches** in `LatticeStore` (representing the versioned Ontology `O`).
  3. Switch `LatticeStore` lookups from full `scan_ave_attr` scans to indexed `slate` AVE / `LongKeyIndex` queries; add VCS CLI/session commands (`branch`, `commit`, `patch`, `deps`, `merge`).

### Phase L5a — RVSDG Middle-End, Tag Erasure & `wasm32` Backend
- **Files:** `src/rvsdg.rs` *(new)*, `src/pe.rs` *(new)*, `src/backend/wasm.rs` *(new)*, `src/egraph.rs`, `tests/l5a_tests.rs` *(new)*.
- **Deliverables:**
  1. Implement `pe` (intensional partial evaluation, typed by `OptimiseL`) and verified tag erasure (`tagged[f, n] -> f`).
  2. Define `DIALECT_RVSDG` (`Gamma`, `Theta`, `Lambda`, `Apply`, `State`) in `TermPool` and lower `Core + Jets + DIALECT_CAP → RVSDG`, optimizing with `EGraph`.
  3. Implement `DIALECT_WASM` lowering + thin WASM binary emitter (`wasm32`) and cache `(term_hash, wasm32)` artifacts in `slate`, differentially tested against `run_tree`.

### Phase L5b — Native Multi-Arch Backends (`aarch64` + `x86_64`) & Tiered Runtime
- **Files:** `src/machir.rs` *(new)*, `src/regalloc.rs` *(new)*, `src/backend/{aarch64,x86_64}.rs` *(new)*, `src/vm.rs` *(new)*.
- **Deliverables:**
  1. Implement `DIALECT_MACHIR`, declarative ISLE-style instruction-selection `RuleBook`s for `aarch64` and `x86_64`, and a shared SSA register allocator.
  2. Build Tier-0 bytecode/tree VM + Tier-1 `(term_hash, target_arch)` native JIT/AOT cache with benchmark parity against raw Rust (`lattice/bench`).
  3. Begin self-hosting the S-expression reader, macro expander, and `pe`/Futamura specializer inside `lattice` itself.

### Phase L6 — `Ability` Dialect, DBOS Effect Runtime & Distributed Hash-Sync
- **Files:** `src/ability.rs` *(new)*, `src/dbos.rs` *(new)*, `src/sync.rs` *(new)*.
- **Deliverables:**
  1. Add `DIALECT_ABILITY` (evidence-passing + delimited-continuation lowering) and implement DBOS (`TxRead`, `TxWrite`, `Spawn`, `Await`, `CapCheck`) as standard abilities over `slate::GroupCommitDb`.
  2. Implement `STRATA01` hash-sync protocol + dynamic consensus over `slate` WAL epochs for distributed Unison-style closure execution.
