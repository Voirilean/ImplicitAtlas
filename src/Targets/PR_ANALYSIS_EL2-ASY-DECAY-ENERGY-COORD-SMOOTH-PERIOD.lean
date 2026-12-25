import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothPeriodic

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_period 
{E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)

    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ)
 :

    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)

    let C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2) (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)

    (∀ v : V, ‖v‖ < ρ →
      Function.Periodic (fun t : ℝ => vertical (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => timeDeriv (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => C (t,v)) 1 ∧
      Function.Periodic (fun t : ℝ => R₀ (t,v)) 1) ∧
    (∀ t : ℝ, Function.Bijective (vertical (t,0)) ∧ C (t,0) = L t ∧ R₀ (t,0) = 0)
 := energyPulledPeriodAndCentre I hI G e ρ he
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
