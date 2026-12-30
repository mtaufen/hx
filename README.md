# hx

Experimental, formally verified, high-performance systems stack in **Rust + [Verus](https://github.com/verus-lang/verus)**:

- **[`strata/`](strata/README.md)** — Hybrid transient/CoW `Val64` data-structure engine, canonical BLAKE3 Merkle DAG, `secure_scrub` zeroization, and anti-DAG-bomb `STRATA01` wire format (`547` Verus-verified items).
- **[`slate/`](slate/README.md)** — Embedded ACID EAV/AVE/VAE Datalog & MVCC database built natively on `strata`, featuring Leapfrog Triejoin (`wcoj`), semi-naive fixpoint rules, adaptive indexes, and group-commit WAL (`369` Verus-verified items).
- **[`lattice/`](lattice/README.md)** — Formally verified homoiconic dialect kernel (`Val64`/de-Bruijn `TermPool` w/ `Ref`/`CycleRef` + `verify_proof`), big-step CBV 5-rule Triage Calculus (`tree_core`) + Ontology typing kernel (`ontology`), proof-producing slotted e-graph (`EGraph` + incremental `SlateDb` WCOJ), MLIR/Pyrosome multi-dialect lowering (`core` → `Δ`/`▽` Triage Calculus, `arith` → `ssa`, Twizzler `cap`), Unison-style VCS (Namespaces, Causals, Branches, 3-way merge, Proof-Carrying Patches, artifact cache), hygienic sets-of-scopes macros, and portable `STRATA01` `TermBundle`s (`193` Verus-verified items).

See [`AGENTS.md`](AGENTS.md) and [`docs/verus-and-rust-practices.md`](docs/verus-and-rust-practices.md) for toolchain workflow, verification standards, and engineering practices.
