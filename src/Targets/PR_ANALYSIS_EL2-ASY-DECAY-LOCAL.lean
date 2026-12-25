import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Local
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_LOCAL  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ)
    (μ : ℝ) (hμ : μ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
      ∀ ξ, SmallFloerCylinder σ J H e r ε ξ →
        (∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤
          r.decayBound μ gap s (endpointNorms r ξ).1 (endpointNorms r ξ).2) →
        DecayOn r ξ μ gap C :=
  cylinderInterior I hI G hG A gap hA hg e ρ he μ hμ
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
