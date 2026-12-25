import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Smooth
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_COORD_SMOOTH {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    let C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2) (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let K : ℝ → V →L[ℝ] V := fun t => -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse)

    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ ∧
      (∀ p : ℝ × V, ‖p.2‖ < r₀ → Function.Bijective (vertical p)) ∧
      ContDiffOn ℝ ∞ C {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ R₀ {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => C (t,v)) 1 ∧
        Function.Periodic (fun t : ℝ => R₀ (t,v)) 1) ∧
      (∀ t : ℝ, C (t,0) = L t ∧ R₀ (t,0) = 0) :=
  cylinderPulledSmooth I hI G hG A gap hA hg e ρ he
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
