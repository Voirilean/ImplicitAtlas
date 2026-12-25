import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalNorm

/-!
# Interior estimates on long cylinders (Pardon C.11.1 and C.11.2)

The assembly of the local coordinate form of the Floer equation, the interior estimate for the
graph and the transfer of the circle `L²` bound to the local square.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

theorem cylinderInterior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
        DecayOn r ξ μ gap C := by
  obtain ⟨δ, K, R, hδ, hδρ, hc, heq⟩ := cylinderCoordinates I hI G e ρ he
  obtain ⟨ε, hε, hεδ, C, hC, h⟩ := graphLocalBound δ hδ K R hc
  refine ⟨ε, hε, hεδ.trans hδρ, fun k => C k * Real.exp |μ * gap|,
    fun k => mul_pos (hC k) (Real.exp_pos _), ?_⟩
  intro r _ ξ hξ hcircle x hx hd k
  have hξδ : SmallFloerCylinder σ J H e r δ ξ :=
    ⟨hξ.1, hξ.2.1, fun y hy => ⟨(hξ.2.2.1 y hy).1, lt_of_lt_of_le (hξ.2.2.1 y hy).2 hεδ⟩,
      hξ.2.2.2⟩
  have h1 := h r ξ hξ.2.1 (fun y hy => (hξ.2.2.1 y hy).2) (fun y hy => heq r ξ hξδ y hy) x hx hd k
  have h2 := circleToSquare μ gap r ξ hξ.1 (fun y hy => (hξ.2.2.1 y hy).1) hcircle x hx hd
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (hC k).le

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
