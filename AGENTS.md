# hx Repository Agent Guide

This repository hosts experimental, formally verified, high-performance systems crates in Rust + [Verus](https://github.com/verus-lang/verus):
- `strata/` — Hybrid transient/CoW `Val64` data-structure engine, canonical BLAKE3 Merkle DAG, and anti-DAG-bomb `STRATA01` wire format.
- `slate/` *(planned)* — Embedded database format & Datalog query engine built natively on `strata` (inspired by Datalevin and TigerBeetle).

## Toolchain & Verification Workflow

Always load Cargo/Rust into PATH and run **both** Verus verification and `cargo test` in any verified crate:

```bash
source "$HOME/.cargo/env"
# Fast Verus verification (pure-Rust verified path, zero axioms/admits):
verus --crate-type=lib src/lib.rs --triggers-mode silent
# Full Cargo + Verus verification (with Cargo features):
cargo verus verify
# Runtime unit/integration tests & release benchmarks:
cargo test
cargo run --release --manifest-path bench/Cargo.toml
```

Current environment toolchain: `rustc 1.100.0`, `verus 0.2026.11.29.f823b28` (`~/.local/bin/verus`).

## Mandatory Engineering Standards

1. **Zero `assume` / `admit`**: Never leave `assume(...)` or `admit()` in proofs. Restrict `#[verifier::external_body]` to narrow, auditable boundaries (SIMD crate FFI wrappers with verified pure-Rust equivalents, `f64::{to_bits,from_bits}`, OS storage/clock syscalls).
2. **Dual-build discipline**: Every `verus!` file must compile cleanly under both `verus` / `cargo verus verify` **and** standard `cargo test --release`. Declare `verus_only` and `verus_keep_ghost` in `[lints.rust] unexpected_cfgs`.
3. **Explicit resource & security bounds**: Enforce `MAX_DEPTH` / allocation budgets in verified signatures (`decreases`), validate untrusted inputs in linear time (anti-DAG-bomb / checksums), and support `secure_scrub` zeroing on sensitive deletions.
4. **Measure in `--release` (`LTO = thin`)**: Benchmark every hot-path optimization against raw Rust baselines and inspect compiler warnings.

See [`docs/verus-and-rust-practices.md`](docs/verus-and-rust-practices.md) for detailed Verus proof patterns, arena/CoW invariants, and performance lessons extracted from `strata/`.
