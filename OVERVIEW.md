# Implicit Atlas

## Formalization Goal

形式化John Parodn的An algebraic approach to virtual fundamental cycles on moduli spaces of pseudo-holomorphic curves。参考docs/share下的路线图。

## Project Layout (Module Root: `ImplicitAtlas`)

- `OVERVIEW.md`: High-level project overview and roadmap.
- `docs/`: Reference papers and mathematical notes (`docs/shared/` is writable by agents for sharing papers and reference notes).
- `src/ImplicitAtlas.lean`: Auto-generated umbrella module exporting `ImplicitAtlas.Specs.*` and `ImplicitAtlas.Impl.*`.
- `src/ImplicitAtlas/Specs/`: Shared formal definitions and interface specifications (immutable once published).
- `src/ImplicitAtlas/Impl/`: Implementation and proof modules owned by cards (strictly forbidden from importing `Targets.*`).
- `src/Targets/<CardCode>.lean`: Private per-card verification targets (never exported to downstream projects).
- `.deps/<upstream-slug>/`: Read-only view of pinned upstream project dependencies (`OVERVIEW.md` and exported `src/<UpstreamModuleRoot>/**`).
- `notes/<CardCode>.tex`: Per-card mathematical proof notes.
- `test/Test/AxiomAudit.lean`: Auto-generated explicit axiom audit script.
