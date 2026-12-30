# hx Repository Agent Guide

This repository hosts experimental, formally verified, high-performance systems crates in Rust + [Verus](https://github.com/verus-lang/verus):
- `strata/` — Hybrid transient/CoW `Val64` data-structure engine, canonical BLAKE3 Merkle DAG, and anti-DAG-bomb `STRATA01` wire format (`547` verified).
- `slate/` — Embedded ACID EAV/AVE/VAE Datalog & MVCC database built natively on `strata`, with `wcoj` Leapfrog Triejoin, adaptive indexes, and group-commit WAL (`369` verified).
- `lattice/` — Formally verified homoiconic dialect kernel (`TermPool` w/ `Ref`/`CycleRef` + `verify_proof`), big-step CBV 5-rule Triage Calculus (`tree_core`) + Ontology typing kernel (`ontology`), proof-producing slotted e-graph (`EGraph` + incremental `SlateDb` WCOJ), multi-dialect lowering (`core` → `Δ`/`▽` Triage, `arith` → `ssa`, Twizzler `cap`), Unison-style VCS (Namespaces, Causals, Branches, 3-way merge, Proof-Carrying Patches, artifact cache), sets-of-scopes hygienic macros, and portable `TermBundle`s (`193` verified).

## Toolchain & Verification Workflow

Always load Cargo/Rust into PATH and run **both** Verus verification and `cargo test` in any verified crate:

```bash
source "$HOME/.cargo/env"
# Fast Verus verification (pure-Rust verified path, zero axioms/admits):
verus --crate-type=lib src/lib.rs --triggers-mode silent
# Full Cargo + Verus verification (with Cargo dependencies):
cargo verus verify
# Runtime unit/integration tests & release benchmarks:
cargo test --release
cargo run --release --manifest-path bench/Cargo.toml
```

(In `slate/` and `lattice/`, `verus --crate-type=lib src/lib.rs --triggers-mode silent` verifies the `#[cfg(not(verus_only))]`-gated pure-Rust kernel, while `cargo verus verify` verifies the full crate dependency graph.)

Current environment toolchain: `rustc 1.100.0`, `verus 0.2026.11.29.f823b28` (`~/.local/bin/verus`).

## Mandatory Engineering Standards

1. **Zero `assume` / `admit`**: Never leave `assume(...)` or `admit()` in proofs. Restrict `#[verifier::external_body]` to narrow, auditable boundaries (SIMD crate FFI wrappers with verified pure-Rust equivalents, `f64::{to_bits,from_bits}`, OS storage/clock syscalls).
2. **Dual-build discipline**: Every `verus!` file must compile cleanly under both `verus` / `cargo verus verify` **and** standard `cargo test --release`. Declare `verus_only` and `verus_keep_ghost` in `[lints.rust] unexpected_cfgs`.
3. **Explicit resource & security bounds**: Enforce `MAX_DEPTH` / allocation budgets in verified signatures (`decreases`), validate untrusted inputs in linear time (anti-DAG-bomb / checksums), and support `secure_scrub` zeroing on sensitive deletions.
4. **Measure in `--release` (`LTO = thin`)**: Benchmark every hot-path optimization against raw Rust baselines and inspect compiler warnings.

See [`docs/verus-and-rust-practices.md`](docs/verus-and-rust-practices.md) for detailed Verus proof patterns, arena/CoW invariants, and performance lessons extracted from `strata/`.
