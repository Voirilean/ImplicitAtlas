import ImplicitAtlas.Specs.Full.HF.ConnectedMFCalcSplit

/-!
# Flat 3-way split specification for `XT3_HF_ORDINARY_DIAGRAM`

Decomposes `OrdinaryDiagramStep` (Pardon §§10.2–10.3) into three mutually independent flat `PROOF`
subcards via explicit structured bundles (zero shared-witness quantifier inversion):

1. `UniversalFloerCurveStep` (`XT3_HF_UNIVERSAL_CURVE`): constructs `UniversalFloerCurveBundle`,
   packaging the universal Floer curve families `U r` (for `1 ≤ r`) over smooth base/curve
   manifolds `(Bm r, Cm r)` together with universality (`IsUniversal`).
2. `OrdinaryParameterStep` (`XT3_HF_ORDINARY_PARAMETER`): given `(M, H, F)` with `Regular F`,
   constructs `OrdinaryParameterBundle M H`, packaging the ordinary Floer parameter `B`, basepoint
   `x`, Chern and area period homomorphisms `(c, a)` with `ChernPeriod` / `AreaPeriod`, reference
   Morse-Smale pair `(J, H₀, gradient, smale)`, and a `0`-cell `point : B.S.cell 0` with
   `B.H point = H`.
3. `OrdinaryFlowRealizationStep` (`XT3_HF_ORDINARY_FLOW_REALIZATION`): given any ordinary Floer
   parameter `B : Ordinary.Parameter M`, constructs `OrdinaryFlowRealizationBundle B`, packaging
   the equivariant flow category diagram `D : B.Diagram` and its Gromov realization
   `R : Ordinary.Realization B D`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Full.HF.OrdinaryDiagramSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerMorseMF
open ImplicitAtlas.Full.HF.ConnectedMFCalcSplit
open FA MC.Comparison

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- Child 1 bundle (`XT3_HF_UNIVERSAL_CURVE`): universal Floer curve families `U r` for `1 ≤ r`
with smooth manifold charts on base and total spaces. -/
structure UniversalFloerCurveBundle where
  Bm : ℕ → Type
  Cm : ℕ → Type
  [topB : ∀ r, TopologicalSpace (Bm r)]
  [topC : ∀ r, TopologicalSpace (Cm r)]
  EBm : ℕ → Type
  [normB : ∀ r, NormedAddCommGroup (EBm r)]
  [realB : ∀ r, NormedSpace ℝ (EBm r)]
  HBm : ℕ → Type
  [topHB : ∀ r, TopologicalSpace (HBm r)]
  ECm : ℕ → Type
  [normC : ∀ r, NormedAddCommGroup (ECm r)]
  [realC : ∀ r, NormedSpace ℝ (ECm r)]
  HCm : ℕ → Type
  [topHC : ∀ r, TopologicalSpace (HCm r)]
  IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)
  ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)
  [chartB : ∀ r, ChartedSpace (HBm r) (Bm r)]
  [chartC : ∀ r, ChartedSpace (HCm r) (Cm r)]
  U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)
  universal : ∀ r h, (U r h).IsUniversal

attribute [local instance]
  UniversalFloerCurveBundle.topB UniversalFloerCurveBundle.topC
  UniversalFloerCurveBundle.normB UniversalFloerCurveBundle.realB
  UniversalFloerCurveBundle.topHB UniversalFloerCurveBundle.normC
  UniversalFloerCurveBundle.realC UniversalFloerCurveBundle.topHC
  UniversalFloerCurveBundle.chartB UniversalFloerCurveBundle.chartC

section Bundles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
  (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)

/-- Child 2 bundle (`XT3_HF_ORDINARY_PARAMETER`): ordinary Floer parameter package, basepoint,
Chern and area period homomorphisms, reference Morse-Smale pair, and target vertex for `H`. -/
structure OrdinaryParameterBundle where
  B : Ordinary.Parameter M
  x : X
  c : sphereGroup B.disk x →+ ℤ
  a : sphereGroup B.disk x →+ ℝ
  cperiod : ChernPeriod B.disk M c
  aperiod : AreaPeriod B.disk M a
  J : MC.CompatibleJ M
  H₀ : X → ℝ
  gradient : MC.GradientFlow J H₀
  smale : MC.IsMorseSmale gradient
  point : B.S.cell 0
  hamiltonian : B.H point = H

variable {M H}

/-- Child 3 bundle (`XT3_HF_ORDINARY_FLOW_REALIZATION`): equivariant flow category diagram and
Gromov realization for a given ordinary Floer parameter `B`. -/
structure OrdinaryFlowRealizationBundle (B : Ordinary.Parameter M) where
  D : B.Diagram
  R : Ordinary.Realization B D

end Bundles

/-! ### The three flat child obligations -/

/-- Child 1 (`XT3_HF_UNIVERSAL_CURVE`): universal Floer curve families for all `r ≥ 1`. -/
noncomputable def UniversalFloerCurveStep : Prop :=
  Nonempty UniversalFloerCurveBundle

/-- Child 2 (`XT3_HF_ORDINARY_PARAMETER`): ordinary parameter package, periods, Morse-Smale pair,
and target vertex realizing `H`. -/
noncomputable def OrdinaryParameterStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (F : Flow H), Regular F →
    Nonempty (OrdinaryParameterBundle M H)

/-- Child 3 (`XT3_HF_ORDINARY_FLOW_REALIZATION`): equivariant flow category diagram and Gromov
realization for an arbitrary ordinary Floer parameter `B`. -/
noncomputable def OrdinaryFlowRealizationStep : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    {M : GW.ClosedSymplectic E X} (B : Ordinary.Parameter M),
    Nonempty (OrdinaryFlowRealizationBundle B)

end ImplicitAtlas.Full.HF.OrdinaryDiagramSplit
end
