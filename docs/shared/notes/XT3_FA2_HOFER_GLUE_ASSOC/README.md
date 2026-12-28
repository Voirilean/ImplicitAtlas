# XT3_FA2_HOFER_GLUE_ASSOC Split Backup

- **Card**: `implicit-atlas:XT3_FA2_HOFER_GLUE_ASSOC` (C.13.5 · 核粘合定向同构的结合律, `splitDepth = 3`)
- **Session**: `07ad42af-5673-428c-8a3e-44cc72138ec8`
- **Test Harness Compile**: `scratch/TestAssocSplit.lean` — **PASSED** (job `18b0819d-df4d-46ae-ae28-de1edbffbbfa`, zero errors, zero warnings, zero `sorry`)
- **Submitted Split Job**: `9c50fbdf-8c4f-45d2-8fac-16ec326513d9` (`SPLIT_TYPECHECK`, queued at `2026-12-28T20:58:35Z`)

## Mathematical Verification & Reduction Overview

Target statement `FloerGluingAssocStep` (Pardon `arXiv:1309.2370v6` §C.13.5, pp. 197–199, eq. (C.13.5); [FH93, Thm. 10]) is verified true:
- Koszul sign identity in `ℕ`:
  `((d₁ + d₂ + (n₁ + n₂)) * n₃ + (d₁ + n₁) * n₂) = ((d₁ + n₁) * (n₂ + n₃) + (d₂ + n₂) * n₃)`.
- Reassociation of concatenated frames `(K₁ × K₂) × K₃ ≃ K₁ × (K₂ × K₃)` and `(Aux n₁ × Aux n₂) × Aux n₃ ≃ Aux n₁ × (Aux n₂ × Aux n₃)` is order-preserving (positive determinant).
- By `FloerGluingFamilyNatural`, `HoferLocal.proved`, and `HoferLocal.Existence.Smooth.proved` (plus discrete constancy for `Subsingleton T.E`), arbitrary triples reduce to `SmoothTripleData` (smooth, end-constant for `|s| ≥ R₀`, compactly supported surjective stabilizations `C₁, C₂, C₃`).

## Flat 4-Child Proof-Carrying Split (`experimentalFeatures = true`)

- **Shared Spec**: `src/ImplicitAtlas/Specs/Full/EL/FloerGluingAssocSplit.lean` (616 lines, all `def`/`abbrev` explicitly `noncomputable`, zero `sorry`)
- **Parent Reduction**: `src/ImplicitAtlas/Impl/Full/XP/Completion/FredholmAnalysis/HoferGluing/Associativity/Basic.lean` (1349 lines, zero `sorry`) + `notes/XT3_FA2_HOFER_GLUE_ASSOC.tex`
- **4 Flat Independent Children (`dependsOn: []`)**:
  1. `XT3_FA2_HOFER_GLUE_ASSOC_TRANS` (`TripleFamilyTransportStep`, priority 125) — `.../Associativity/FamilyTransport`
  2. `XT3_FA2_HOFER_GLUE_ASSOC_GEOM` (`TripleGluingGeometryStep`, priority 124) — `.../Associativity/TripleGeom`
  3. `XT3_FA2_HOFER_GLUE_ASSOC_TRIPLE` (`TripleGluingLinearStep`, priority 123) — `.../Associativity/TripleLinear`
  4. `XT3_FA2_HOFER_GLUE_ASSOC_COMP` (`TripleEndpointCompareStep`, priority 122) — `.../Associativity/EndpointCompare`

Full `split.json` is backed up alongside this file in `docs/shared/notes/XT3_FA2_HOFER_GLUE_ASSOC/split.json`.
