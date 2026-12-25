import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Spectral
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Regularity
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality

/-!
# Convexity of the circle energy of a small Floer cylinder

(C.11.4)–(C.11.9): assembly of the coordinate equation, the spectral integrals of the asymptotic
operator, the regularity of the circle energy and the differential inequality.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- **(C.11.9)** The squared circle norm of a small Floer cylinder is continuous, twice
differentiable inside, bounded, and satisfies the spectral convexity inequality. -/
theorem cylinderEnergy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
          (2 * max μ (1/2) * gap)^2 * (fun s : ℝ => (circleNorm ξ s)^2) s ≤ deriv (deriv (fun s : ℝ => (circleNorm ξ s)^2)) s) := by
  obtain ⟨r₀, L, K, B, Q, hr₀, hr₀ρ, hL, hK, hB, hQ, hper, hzero, heq⟩ :=
    cylinderCoordinateEquation I hI G hG A gap hA hg e ρ he
  have hSpec := cylinderSpectralIntegrals I hI G hG A gap hA hg L K hL hK
  obtain ⟨ε, hε, hεr, hineq⟩ := cylinderEnergyLowerBound L K B Q r₀ gap μ hr₀ hg.1 hμ hSpec
    ⟨hB, hQ, hper, hzero⟩
  refine ⟨ε, hε, hεr.trans hr₀ρ, fun r hr ξ hξ => ?_⟩
  have hξ' : ContinuousOn ξ (cylinderDomain r) ∧
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) ∧
      (∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x ∧ ‖ξ x‖ < ε) :=
    ⟨hξ.1, hξ.2.1, hξ.2.2.1⟩
  have hξ₀ : SmallFloerCylinder σ J H e r r₀ ξ :=
    ⟨hξ.1, hξ.2.1, fun x hx => ⟨(hξ.2.2.1 x hx).1, (hξ.2.2.1 x hx).2.trans_le hεr⟩, hξ.2.2.2⟩
  have heqn := heq r hr ξ hξ₀
  obtain ⟨h1, h2, h3, h4⟩ := cylinderEnergyRegularity r hr ε hε ξ hξ'
  refine ⟨h1, h2, h3, fun s hs => ?_⟩
  rw [h4 s hs]
  exact hineq r hr ξ hξ' heqn s hs

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
