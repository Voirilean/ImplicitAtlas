import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_COORD_ASM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    ∃ (r₀ : ℝ) (L K : ℝ → V →L[ℝ] V) (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V),
      0 < r₀ ∧ r₀ ≤ ρ ∧ L = (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
        ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)) ∧
      K = (fun t : ℝ => -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse)) ∧
      ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1 ∧
        Function.Periodic (fun t : ℝ => Q (t,v)) 1) ∧
      (∀ t : ℝ, B (t,0) = 0 ∧ Q (t,0) = 0 ∧
        fderiv ℝ (fun v : V => Q (t,v)) 0 = 0) ∧
      (∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
        ∀ ξ, SmallFloerCylinder σ J H e r r₀ ξ →
        (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) + L (x 0) (fderiv ℝ ξ x (planeDir 0)) +
      K (x 0) (ξ x) + B (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) +
      Q (x 0, ξ x) = 0)) :=
  cylinderCoordinateEquation I hI G hG A gap hA hg e ρ he
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
