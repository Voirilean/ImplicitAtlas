import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Spectral
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_SPEC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (L K : ℝ → V →L[ℝ] V) (hL : L = (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
        ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)))
    (hK : K = (fun t : ℝ => -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse))) :
    Continuous L ∧ Continuous K ∧ (∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖) ∧
      (∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
        gap^2 * (∫ t : ℝ, ‖f t‖^2 ∂orbitMeasure) ≤ (∫ t : ℝ, ‖(L t (deriv f t) + K t (f t))‖^2 ∂orbitMeasure)) ∧
      (∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
        (∫ t : ℝ, ⟪f t, (L t (deriv g t) + K t (g t))⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪(L t (deriv f t) + K t (f t)), g t⟫ ∂orbitMeasure)) :=
  cylinderSpectralIntegrals I hI G hG A gap hA hg L K hL hK
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
