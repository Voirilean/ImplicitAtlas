import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Specs.Full.EL.FloerEnds
import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Specs.Full.EL.FloerLinearization
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
# Fredholm determinant lines, integer orientations and finite dimensional stabilization

Pardon, arXiv:1309.2370v6, B.13 pp. 163–164; C.13.2–3 pp. 192–199, (C.13.4–5), (C.13.19–22).
This is the assembling module of the analytic group `EL` (card EL05).  It imports the
statement modules of the group and publishes the parameterless transparent proposition
`FredholmAnalysis : Prop`, the conjunction of all statements of the group.

## What is re-exported

The real determinant line of a Fredholm operator `D : W →L[ℝ] Y` is the space of linear maps
from the top forms of the kernel to the top forms of the cokernel,
`det ker D ⊗ (det coker D)* = Hom(Λ^max ker D, Λ^max coker D)`, in `FredholmLine.lean`:

* `determinantModel D : Type` — `abbrev` on `topRealForms (operatorKernel D) →ₗ[ℝ]
  topRealForms (operatorCokernel D)`, with `topRealForms V = AlternatingMap ℝ V ℝ (Fin (Module.finrank ℝ V))`.
* `determinantParity D : ZMod 2` — the Fredholm index modulo two; it is kept through all
  constructions and is never replaced by a parity of the dimension of the kernel.
* `stabilizedValue D L : F × W →ₗ[ℝ] Y`, the stabilized operator `Λ ⊕ D` of (C.13.21)
  (auxiliary directions first), `(a, w) ↦ L a + D w`, with the exact stabilization sequence
  `stabilizationInclusion`, `stabilizationProjection`, `stabilizationBoundary`.
* `stabilizedKernel`, `stabilizedModel` (the chart model `det K ⊗ (det F)*`), and the integer
  orientation line `fredholmOrientation D = orientationLattice (determinantModel D)` of odd
  integer valued functionals, which is a rank one `ℤ`-module of parity `determinantParity D`
  once `D` is Fredholm.  The real determinant line and the integer orientation line are
  distinct objects; the latter is read from the former through `DetFrame.eval`, never
  identified with it.

These definitions are *not* repeated here: the target of the card checks by `rfl` that the
names resolve to the displayed forms (see `Impl/Full/EL/FredholmDeterminant/Basic.lean`).

## The statements

`FredholmAnalysis` is the conjunction of the parameterless propositions of the group; each
conjunct quantifies the original mathematical inputs (charts, cocycles, weights, operators,
paths, frames) and keeps every construction and compatibility on the conclusion side.

* `SobolevLegalityAnalysis` — B.1.5–8, B.4–5, C.1.6 (EL01, EL02, EL05S): local chart Sobolev
  spaces and embeddings, the Banach model of sections of a bundle over a compact surface, the
  comparison of the section atlas, point values, exponential transport and moving intersections.
* `AsymptoticAnalysis` — B.5.2, C.11.1–2 (EL03, EL05B): the angular mode decomposition, the
  spectral claim for the asymptotic operator of a main end (self-adjoint, spectral gap,
  exponential decay) and the interior estimate.
* `EllipticFredholmAnalysis` — Lemma B.5.2 pp. 145–146, C.4 p. 174, C.5 pp. 174–175,
  C.11 pp. 188–191 (EL04): local elliptic estimates and node removability, compact
  normalization, cylindrical Fredholm property, weighted inclusion square, compact order zero
  part and lifting, the three abstract stability facts, and the comparison of the ordinary and
  weighted rows of the linearized operator `D_{α,w,y}` of (C.5.3).
* `StabilizationAnalysis` — C.13.2–3, (C.13.21): the determinant line and the chart model
  have rank one, the index shift `ind K = ind D + dim F`, the chart is independent of the
  adapted frames and lifts, its permutation cost, the case of a surjective operator, its
  naturality and its compatibility with direct sums.
* `IntegralOrientationAnalysis` — B.13, C.13.2: the integer orientation line read from the
  real line, its tensor product and interchange sign, duality, and the direct sum formula.
* `DeterminantFamilyAnalysis` — C.13.3, (C.13.19–22): stabilization of a Fredholm family over
  an interval, the correction of the right inverse, the charts of the determinant family, the
  existence of the path lifting and of the compact comparison, and the transport laws (locally
  constant transitions, agreement with the compact comparison).
* `FloerLinearizationAnalysis`, `FloerDerivativeAnalysis`, `FloerSectionAnalysis`,
  `FloerEndAnalysis`, `FloerConnectionAnalysis`, `FloerCoordinateAnalysis`, `FloerMapAnalysis`,
  `FloerRelativeAnalysis`, `FloerThickeningAnalysis`, `FloerTopologyAnalysis`, `FloerTubeAnalysis`
  — C.13.2–5 pp. 192–194 (EL05 subcards): the Floer cylinder data, the weighted models of the
  source and target, the original linearized operator and its comparison with the weighted
  model, the Fredholm property and the conjugation of the modelled linearizations.
* `FloerHoferAnalysis` — C.13.2, (C.13.5), (C.13.21)–(C.13.24) pp. 192–194, 197–199, with
  [FH93, Theorem 10, Proposition 9] (EL05H): the orientation local system `o_{p,q}`, the
  coherence of the transports, the frame independence of the conjugation, the existence and
  uniqueness of the gluing isomorphism `Φ : o_{p,q} ⊗ o_{q,r} → o_{p,r}`, its naturality and
  associativity, and the comparison criteria.

## Scope

Every conjunct is a **statement to be proved**; none is used as a hypothesis anywhere in the
group and no conjunct is a field of a structure.  No global trivialization of a determinant
line and no gluing compatibility is presupposed: the transports and the gluing isomorphisms
are constructed and characterized in the conclusions.  The remaining analytic input of the
gluing theorem B.1.1 (the boundary maps and the norm estimates of (C.13.22)–(C.13.24)) is left
to the gluing cards AN05–AN08, which compare the two local charts on concrete boundary
diagrams through `FloerComparisonCriteria`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

/-- **The Fredholm analysis of the project** (statement to be proved; none of the conjuncts is
used as a hypothesis anywhere): the Sobolev legality of the geometric inputs
(`SobolevLegalityAnalysis`), the end spectrum and decay (`AsymptoticAnalysis`), the elliptic
regularity, the Fredholm indices and the weighted comparison of the linearized operator
(`EllipticFredholmAnalysis`), the finite dimensional stabilization and the determinant charts
(`StabilizationAnalysis`), the integer orientation lines and their tensor interchange
(`IntegralOrientationAnalysis`), the determinant families over an interval and their transport
laws (`DeterminantFamilyAnalysis`), the Floer linearizations with their weighted models
(`FloerLinearizationAnalysis`, `FloerDerivativeAnalysis`, `FloerSectionAnalysis`,
`FloerEndAnalysis`, `FloerConnectionAnalysis`, `FloerCoordinateAnalysis`, `FloerMapAnalysis`,
`FloerRelativeAnalysis`, `FloerThickeningAnalysis`, `FloerTopologyAnalysis`, `FloerTubeAnalysis`)
and the Floer–Hofer kernel gluing with coherent orientations (`FloerHoferAnalysis`).
Pardon, arXiv:1309.2370v6, B.1, B.4–B.5, C.1, C.4–C.5, B.13, C.11, C.13.2–5. -/

def FredholmAnalysis : Prop :=
  SobolevLegalityAnalysis ∧
    AsymptoticAnalysis ∧
    EllipticFredholmAnalysis ∧
    StabilizationAnalysis ∧
    IntegralOrientationAnalysis ∧
    DeterminantFamilyAnalysis ∧
    FloerLinearizationAnalysis ∧
    FloerDerivativeAnalysis ∧
    FloerSectionAnalysis ∧
    FloerEndAnalysis ∧
    FloerConnectionAnalysis ∧
    FloerCoordinateAnalysis ∧
    FloerMapAnalysis ∧
    FloerRelativeAnalysis ∧
    FloerThickeningAnalysis ∧
    FloerTopologyAnalysis ∧
    FloerTubeAnalysis ∧
    FloerHoferAnalysis

end ImplicitAtlas.Full.EL
end
