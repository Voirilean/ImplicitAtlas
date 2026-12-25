import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothDerivatives
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothPeriodic

/-!
# A uniform radius on which the vertical derivative is invertible

Pardon, arXiv:1309.2370v6, C.11.4.  At the centre of the ball the vertical derivative is the frame
of the orbit, hence bijective.  Bijectivity is an open condition for the derivative read in a fixed
chart, so it persists near every point of the orbit; compactness of one period and periodicity of
the exponential coordinates give one radius for all times.
-/

noncomputable section

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- There is one radius `r₀ ≤ ρ` such that the vertical derivative of the exponential coordinates
is bijective for all times and all `‖v‖ < r₀`. -/
theorem energyUniformVerticalRadius
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ ∧
      (∀ p : ℝ × V, ‖p.2‖ < r₀ → Function.Bijective (vertical p)) := by
  intro vertical timeDeriv
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hρ : 0 < ρ := he.1
  have hper : Function.Periodic e 1 := he.2.1
  have hcentre : ∀ t : ℝ, Function.Bijective (vertical (t, 0)) := fun t =>
    ((energyPulledPeriodAndCentre I hI G e ρ he).2 t).1
  have hnear : ∀ t : ℝ, ∀ᶠ q in 𝓝 ((t, 0) : ℝ × V), Function.Bijective (vertical q) := by
    intro t
    have hp : ‖((t, (0 : V)) : ℝ × V).2‖ < ρ := by simpa using hρ
    obtain ⟨_, hsmooth, _, hchain⟩ :=
      energyFixedDerivativeSmooth I hI G e ρ he ((t, 0) : ℝ × V) hp
    set a : M := e t 0 with ha
    set fixedV : ℝ × V → V →L[ℝ] E :=
      fun q => fderiv ℝ (fun v => extChartAt I a (e q.1 v)) q.2 with hfixedV
    set D : ℝ × V → E →L[ℝ] E :=
      fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2) with hD
    have hDbij : ∀ q : ℝ × V, e q.1 q.2 ∈ (extChartAt I a).source → Function.Bijective (D q) :=
      fun q hq => (Spectral.chartEquiv I a hq).bijective
    have hmem : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × V), e q.1 q.2 ∈ (extChartAt I a).source ∧
        fixedV q = (D q).comp (vertical q) := hchain.mono fun q hq => ⟨hq.1, hq.2.1⟩
    have h0 := hmem.self_of_nhds
    have hbij0 : Function.Bijective (fixedV (t, 0)) := by
      rw [h0.2]
      exact (hDbij (t, 0) h0.1).comp (hcentre t)
    let e₀ : V ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fixedV (t, 0) : V →ₗ[ℝ] E) hbij0).toContinuousLinearEquiv
    have he₀ : (e₀ : V →L[ℝ] E) = fixedV (t, 0) := by
      ext v
      rfl
    have hopen : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × V),
        fixedV q ∈ Set.range ((↑) : (V ≃L[ℝ] E) → (V →L[ℝ] E)) :=
      hsmooth.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
    filter_upwards [hmem, hopen] with q hq hq'
    obtain ⟨e₁, he₁⟩ := hq'
    have h1 : Function.Bijective (fixedV q) := by
      rw [← he₁]
      exact e₁.bijective
    rw [hq.2] at h1
    exact (Function.Bijective.of_comp_iff' (hDbij q hq.1) (vertical q)).1 h1
  have hunif : ∀ᶠ v in 𝓝 (0 : V), ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (vertical (t, v)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hswap : Tendsto (fun z : V × ℝ => ((z.2, z.1) : ℝ × V)) (𝓝 (0, t)) (𝓝 (t, 0)) :=
      (continuous_snd.prod_mk continuous_fst).tendsto ((0 : V), t)
    exact hswap.eventually (hnear t)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hunif
  refine ⟨min ε ρ, lt_min hε hρ, min_le_right _ _, fun p hp => ?_⟩
  have hp' : dist p.2 0 < ε := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hp (min_le_left _ _)
  have hfr : e (Int.fract p.1) = e p.1 := by
    rw [← Int.self_sub_floor]
    simpa using hper.sub_int_mul_eq ⌊p.1⌋
  have h := hball hp' (Int.fract p.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have heq : vertical (Int.fract p.1, p.2) = vertical p := by
    show mfderiv 𝓘(ℝ,V) I (e (Int.fract p.1)) p.2 = mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    rw [hfr]
  rwa [heq] at h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
