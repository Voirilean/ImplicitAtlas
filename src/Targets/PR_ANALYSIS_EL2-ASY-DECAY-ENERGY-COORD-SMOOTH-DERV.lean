import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothDerivatives

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_derv 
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

    ∀ p : ℝ × V, ‖p.2‖ < ρ →
      let a := e p.1 p.2
      let fixed : ℝ × V → E := fun q => extChartAt I a (e q.1 q.2)
      let D : ℝ × V → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2)
      let fixedV : ℝ × V → V →L[ℝ] E := fun q => fderiv ℝ (fun v => fixed (q.1,v)) q.2
      let fixedT : ℝ × V → E := fun q => fderiv ℝ (fun t => fixed (t,q.2)) q.1 (1 : ℝ)
      ContDiffAt ℝ ∞ fixed p ∧ ContDiffAt ℝ ∞ fixedV p ∧ ContDiffAt ℝ ∞ fixedT p ∧
      (∀ᶠ q in 𝓝 p, e q.1 q.2 ∈ (extChartAt I a).source ∧
        fixedV q = (D q).comp (vertical q) ∧ fixedT q = D q (timeDeriv q))
 := energyFixedDerivativeSmooth I hI G e ρ he
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
