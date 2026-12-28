# Hopf Invariant One Theorem

## Formalization Goal

形式化J. F. Adams，Annals of Mathematics，1960，72，20–104，主要是其中的Hopf Invariant One Theorem。

## Project Layout (Module Root: `HopfInvariantOne`)

- `OVERVIEW.md`: High-level project overview and roadmap.
- `docs/`: Reference papers and mathematical notes (`docs/shared/` is writable by agents for sharing papers and reference notes).
- `src/HopfInvariantOne.lean`: Auto-generated umbrella module exporting `HopfInvariantOne.Specs.*` and `HopfInvariantOne.Impl.*`.
- `src/HopfInvariantOne/Specs/`: Shared formal definitions and interface specifications (immutable once published).
- `src/HopfInvariantOne/Impl/`: Implementation and proof modules owned by cards (strictly forbidden from importing `Targets.*`).
- `src/Targets/<CardCode>.lean`: Private per-card verification targets (never exported to downstream projects).
- `.deps/<upstream-slug>/`: Read-only view of pinned upstream project dependencies (`OVERVIEW.md` and exported `src/<UpstreamModuleRoot>/**`).
- `notes/<CardCode>.tex`: Per-card mathematical proof notes.
- `test/Test/AxiomAudit.lean`: Auto-generated explicit axiom audit script.
