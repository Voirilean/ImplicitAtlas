import ImplicitAtlas.Specs.Full.FA.ChainSystem
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.FA.ResolutionData

/-!
# Resolution π : Z̃• → Z• (Pardon, §7.5, pp. 62–66) — confluence module of card FA06

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5
"Resolution Z̃• → Z•".

This module is the single import under which the locked target `src/Targets/FA06.lean` sees all of
§7.5.  It re-exports the three sub-modules of the split DAG and adds no declaration of its own:

* `ChainSystem` (card FA06-A, with FA06-A1 `FreeResolutionModule`): Definition 7.5.1 —
  `systemBoundary` (the right hand side `μ` of (7.5.1)), `MiddleIndex`, `IsMiddleGenerator`,
  the structure `ChainSystem` (fields `chain`, `products`, `faces`, `boundary`, `parity`),
  `ChainSystem.IsSystemOfChains` (the terms of `μ` are the products (7.1.1) and faces (7.1.2) of
  the chains of the preceding triples) and the statement `Rem752Bijection` of Remark 7.5.2.
* `BoundaryLifting` (card FA06-B): `SemiMap`, `LiftBoundary`, `boundaryLifting` (Proposition 7.5.5
  in face-data form, `n ≥ 0`), the face restriction `LiftBoundary.face`, the statements
  `boundaryLifting_id`, `boundaryLifting_comp`, the fiber product of Remark 7.5.4 / (7.5.2)
  (`SemiBase.fiberProduct`, `SemiMap.fiberSquare`, `boundaryLifting_pullback`) and the literal
  form (7.5.3) via `SemiBase.stdSimplex` / `SemiBase.stdBoundary` (`boundaryRLP`,
  `boundaryLifting_iff_RLP`).
* `ResolutionData` (cards FA06-A2a / A2b1 / A2b2): Definition 7.5.3 (i)–(vi) as the abbreviation
  `ResolutionData E A ω n := ResolutionFundamentalData E A ω n` (the `extends` chain
  `ResolutionAtlasData` → `ResolutionChainData` → `ResolutionFundamentalData`), together with
  `resolutionBoundaryLifting ρ` (Proposition 7.5.5 for the resolution π of the data `ρ`).

`ChainSystem.lean` already imports `ResolutionData` and `BoundaryLifting`; the two further
imports are kept so that the three constituents of the confluence are named at the confluence
point (Lean accepts the repeated transitive imports silently).  Nothing here imports `Targets`.
-/
