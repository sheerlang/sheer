# Sheer

**Sheer** is a verification-first programming language (`v0.0.1`, SemVer `0.x.y`) where specifications and implementation stay aligned in a single `.sheer` source, compiling to deterministic native static binaries.

> **Bootstrap note**: The current Stage 0 bootstrap compiler in this repository is implemented in pure Go 1.24+ (`CGO_ENABLED=0`, zero external dependencies) and uses a Go bootstrap backend (`internal/codegen`) while the language evolves toward self-hosting and an independent native backend. The language specification itself is backend-neutral.

## Quick Start

```bash
# Run syntax, type, layer, and effect checks
go run ./cmd/sheer check .

# Run L2 SMT proof verification + L3 built-in @exclusive actor model checking
go run ./cmd/sheer verify .

# Run semantic contract, effect, and wiring diff (VCS-independent or via Git ref)
go run ./cmd/sheer diff --fail-on-weaken <old-path> <new-path>
go run ./cmd/sheer diff --fail-on-weaken --git-base HEAD .

# Generate protocol-neutral specification Markdown or SpecGraph JSON (sheer.specgraph/v1)
go run ./cmd/sheer doc .
go run ./cmd/sheer spec .

# Run isolated @test functions, execute an entrypoint, or build a native static binary
go run ./cmd/sheer test .
go run ./cmd/sheer run --module service.orders .
go run ./cmd/sheer build --module service.orders -o ./orders .

# Run all Go unit tests and the anti-drift gate
CGO_ENABLED=0 go test ./...
CGO_ENABLED=0 go run ./cmd/sheer-gate check-all
```

## Verification & Specification Toolchain

- **L2 Static Proof (`sheer verify`)**: Uses a single external incremental SMT-LIB2 solver (`z3` by default, swappable to `cvc5` via `--solver cvc5`) with strict fail-closed handling of `unknown`, timeouts, and solver errors. Proves `requires`/`ensures`, `type ... where` refinements, loop `invariant`/`decreases`, actor `invariant`s, `VC-VACUITY`, and arithmetic/division/bounds AoRTE.
- **L3 Actor Model Checking (`sheer verify`)**: Built-in bounded explicit-state BFS model checker over `@exclusive` actor transitions executed directly through the reference interpreter (`internal/interp`), plus optional non-authoritative TLA+ (`.tla` / `.cfg`) export via `--emit-tla <dir>`. Zero Node.js, JVM, or Quint runtime required.
- **Semantic Diff (`sheer diff`)**: Compares two filesystem paths (`<old> <new>`) with zero Git requirement—or a Git snapshot via the mutually exclusive `--git-base <ref> [<head-path>]` flag—detecting contract weakening, effect expansion, `@sealed` transitive changes, layer violations, and handler wiring diffs, with concrete interpreter witness confirmation.
- **Protocol-Neutral Spec & Docs (`sheer doc`, `sheer spec`)**: Emits deterministic Markdown (with Mermaid effect/wiring diagrams) and versioned `sheer.specgraph/v1` JSON while enforcing static `@sensitive` public-boundary non-leakage (`SHR-DOC-SENS-001`).

## Repository Layout

- `spec/keywords.toml` — Single source of truth for Sheer's 15 hard keywords, 31 contextual keywords, 7 standard attributes, and retired/forbidden tokens.
- `cmd/sheer/` — Main `sheer` CLI (`check`, `verify`, `diff`, `doc`, `spec`, `build`, `run`, `test`, `fmt`, `lint`).
- `cmd/sheer-gate/` & `internal/gate/` — Anti-drift verification gate enforcing keyword integrity, Go purity (`CGO_ENABLED=0`, no `unsafe`/`C`, deterministic iteration), protocol neutrality, and `.sheer` sample conformance.
- `internal/cst/`, `internal/sir/`, `internal/interp/`, `internal/codegen/` — Parser/formatter/linter, semantic & effect/layer analyzer, reference interpreter, and Stage 0 bootstrap Go codegen backend.
- `internal/vir/`, `internal/verify/`, `internal/spec/` — Verification IR, L2 SMT + built-in L3 model checker + semantic diff engine, and `sheer.specgraph/v1` specification extractor.
- `examples/` — Representative `.sheer` programs organized by the 3-layer architecture (`domain/`, `workflow/`, `service/`).
- `sheer.toml` — Canonical package and `[layers]` manifest for the example suite.

## Documentation

Language specifications, architecture decision records, and guides live in [`sheerlang/sheer-docs`](https://github.com/sheerlang/sheer-docs).

## License

MIT License — see [LICENSE](LICENSE).
