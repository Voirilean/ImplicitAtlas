import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothFields

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_fields 
{E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)

    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ)
 :

    ∀ p : ℝ × V, ‖p.2‖ < ρ →
      let a := e p.1 p.2
      let D : ℝ × V → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2)
      let Dinv : ℝ × V → E →L[ℝ] E := fun q => mfderiv 𝓘(ℝ,E) I (extChartAt I a).symm (extChartAt I a (e q.1 q.2))
      let fixedJ : ℝ × V → E →L[ℝ] E := fun q => ((D q).comp (J.endo (e q.1 q.2))).comp (Dinv q)
      let fixedH : ℝ × V → E := fun q => D q (show E from hamiltonianField σ (H q.1) (e q.1 q.2))
      ContDiffAt ℝ ∞ fixedJ p ∧ ContDiffAt ℝ ∞ fixedH p
 := energyFixedFieldsSmooth I hI G e ρ he
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
