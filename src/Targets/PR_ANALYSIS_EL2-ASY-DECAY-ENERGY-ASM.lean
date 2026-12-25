import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_ASM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ)
    (μ : ℝ) (hμ : μ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧
      ∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
      ∀ ξ, SmallFloerCylinder σ J H e r ε ξ →
        ContinuousOn (fun s : ℝ => (circleNorm ξ s)^2) ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}) ∧
        ContDiffOn ℝ 2 (fun s : ℝ => (circleNorm ξ s)^2) (interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})) ∧
        (∃ B : ℝ, ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤ B) ∧
        (∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}),
          (2 * max μ (1/2) * gap)^2 * (fun s : ℝ => (circleNorm ξ s)^2) s ≤ deriv (deriv (fun s : ℝ => (circleNorm ξ s)^2)) s) :=
  cylinderEnergy I hI G hG A gap hA hg e ρ he μ hμ
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
