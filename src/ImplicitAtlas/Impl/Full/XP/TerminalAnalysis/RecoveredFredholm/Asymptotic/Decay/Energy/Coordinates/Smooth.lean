import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothRadius
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.SmoothFields

/-!
# Smoothness of the pulled back coefficients

Pardon, arXiv:1309.2370v6, C.11.4.  Near a point of the uniform ball everything is read in one
fixed chart of the target: the coefficient and the residual are compositions of the inverse of the
fixed vertical derivative with the fixed almost complex structure, time derivative and Hamiltonian
field.  Changes of the tangent chart cancel, so these smooth expressions agree with the original
coefficients on a neighbourhood.
-/

noncomputable section

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- The pulled back coefficient `C` and residual `R₀` are smooth and periodic on a uniform ball,
with the values given by the frame at its centre. -/
theorem cylinderPulledSmooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (_hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (_hA : G.isAsymptoticOperator A) (_hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    let C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2)
        (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let K : ℝ → V →L[ℝ] V := fun t =>
      -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse)
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ ρ ∧
      (∀ p : ℝ × V, ‖p.2‖ < r₀ → Function.Bijective (vertical p)) ∧
      ContDiffOn ℝ ∞ C {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ R₀ {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => C (t,v)) 1 ∧
        Function.Periodic (fun t : ℝ => R₀ (t,v)) 1) ∧
      (∀ t : ℝ, C (t,0) = L t ∧ R₀ (t,0) = 0) := by
  intro vertical timeDeriv C R₀ L K
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨r₀, hr₀, hr₀ρ, hbij⟩ := energyUniformVerticalRadius I hI G e ρ he
  have hper := energyPulledPeriodAndCentre I hI G e ρ he
  have hball : IsOpen {p : ℝ × V | ‖p.2‖ < r₀} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have key : ∀ p : ℝ × V, ‖p.2‖ < r₀ → ContDiffAt ℝ ∞ C p ∧ ContDiffAt ℝ ∞ R₀ p := by
    intro p hp
    have hpρ : ‖p.2‖ < ρ := lt_of_lt_of_le hp hr₀ρ
    obtain ⟨_, hV, hT, hchain⟩ := energyFixedDerivativeSmooth I hI G e ρ he p hpρ
    obtain ⟨hJ, hH⟩ := energyFixedFieldsSmooth I hI G e ρ he p hpρ
    let a : M := e p.1 p.2
    let fixedV : ℝ × V → V →L[ℝ] E := fun q => fderiv ℝ (fun v => extChartAt I a (e q.1 v)) q.2
    let fixedT : ℝ × V → E := fun q => fderiv ℝ (fun t => extChartAt I a (e t q.2)) q.1 (1 : ℝ)
    let D : ℝ × V → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2)
    let Dinv : ℝ × V → E →L[ℝ] E := fun q =>
      mfderiv 𝓘(ℝ,E) I (extChartAt I a).symm (extChartAt I a (e q.1 q.2))
    let fixedJ : ℝ × V → E →L[ℝ] E := fun q => ((D q).comp (J.endo (e q.1 q.2))).comp (Dinv q)
    let fixedH : ℝ × V → E := fun q => D q (show E from hamiltonianField σ (H q.1) (e q.1 q.2))
    have hV' : ContDiffAt ℝ ∞ fixedV p := hV
    have hT' : ContDiffAt ℝ ∞ fixedT p := hT
    have hJ' : ContDiffAt ℝ ∞ fixedJ p := hJ
    have hH' : ContDiffAt ℝ ∞ fixedH p := hH
    have hmem : ∀ᶠ q in 𝓝 p, ‖q.2‖ < r₀ ∧ e q.1 q.2 ∈ (extChartAt I a).source ∧
        fixedV q = (D q).comp (vertical q) ∧ fixedT q = D q (timeDeriv q) := by
      filter_upwards [hball.mem_nhds hp, hchain] with q hq h
      exact ⟨hq, h⟩
    have h0 := hmem.self_of_nhds
    have hDbij : Function.Bijective (D p) := (Spectral.chartEquiv I a h0.2.1).bijective
    have hbij0 : Function.Bijective (fixedV p) := by
      rw [h0.2.2.1]
      exact hDbij.comp (hbij p hp)
    let e₀ : V ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fixedV p : V →ₗ[ℝ] E) hbij0).toContinuousLinearEquiv
    have he₀ : (e₀ : V →L[ℝ] E) = fixedV p := by
      ext v
      rfl
    have hinv : ContDiffAt ℝ ∞ (fun q => (fixedV q).inverse) p := by
      have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] E) → (E →L[ℝ] V))
          (fixedV p) := by
        rw [← he₀]
        exact contDiffAt_map_inverse e₀
      exact h.comp p hV'
    have hid : ∀ᶠ q in 𝓝 p, C q = (fixedV q).inverse.comp ((fixedJ q).comp (fixedV q)) ∧
        R₀ q = (fixedV q).inverse (fixedJ q (fixedT q - fixedH q)) := by
      filter_upwards [hmem] with q hq
      obtain ⟨hqr, hqs, hqV, hqT⟩ := hq
      let Dq : E ≃L[ℝ] E := Spectral.chartEquiv I a hqs
      have hF : Function.Bijective (vertical q) := hbij q hqr
      constructor
      · apply ContinuousLinearMap.ext
        intro w
        rw [hqV]
        exact (invariant_conjugate Dq (vertical q) hF (J.endo (e q.1 q.2)) w).symm
      · rw [hqV, hqT]
        exact (invariant_residual Dq (vertical q) hF (J.endo (e q.1 q.2)) (timeDeriv q)
          (show E from hamiltonianField σ (H q.1) (e q.1 q.2))).symm
    constructor
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hid.mono fun q h => h.1)
      exact hinv.clm_comp (hJ'.clm_comp hV')
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hid.mono fun q h => h.2)
      exact hinv.clm_apply (hJ'.clm_apply (hT'.sub hH'))
  refine ⟨r₀, hr₀, hr₀ρ, hbij, fun p hp => (key p hp).1.contDiffWithinAt,
    fun p hp => (key p hp).2.contDiffWithinAt, fun v hv => ?_, fun t => (hper.2 t).2⟩
  have h := hper.1 v (lt_of_lt_of_le hv hr₀ρ)
  exact ⟨h.2.2.1, h.2.2.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
