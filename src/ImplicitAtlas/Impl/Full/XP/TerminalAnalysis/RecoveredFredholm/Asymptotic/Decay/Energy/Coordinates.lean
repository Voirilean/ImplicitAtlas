import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Smooth
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Linearization
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Pullback

/-!
# The Floer equation of a small cylinder as a perturbation of the asymptotic operator

In the exponential coordinates of a non-degenerate orbit the Floer equation of a small cylinder is
`∂ₛ₊ ξ + L(t) ∂ₜ ξ + K(t) ξ + B(t, ξ) ∂ₜ ξ + Q(t, ξ) = 0` with a uniform radius `r₀`, where `L`
is the almost complex structure read in the frame, `K` the linearisation of the zeroth order term,
`B` vanishes on the zero section and `Q` vanishes to second order there.  This assembles the
smoothness, linearisation and pull-back statements of the coefficient `C = L + B` and of the
residual `R₀ = K v + Q`.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- **The Floer equation in the exponential coordinates of the orbit**, with smooth periodic
perturbation coefficients on a uniform ball. -/
theorem cylinderCoordinateEquation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
      Q (x 0, ξ x) = 0)) := by
  obtain ⟨r₀, hr₀, hr₀ρ, hbij, hC, hR, hper, hcentre⟩ :=
    cylinderPulledSmooth I hI G hG A gap hA hg e ρ he
  obtain ⟨hK, hDR⟩ := cylinderPulledLinearization I hI G hG A gap hA hg e ρ he
  have hpde := cylinderPulledEquation I hI G hG A gap hA hg e ρ he
  set vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2 with hvertical
  set timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    with htime
  set C : ℝ × V → V →L[ℝ] V := fun p =>
    (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p)) with hCdef
  set R₀ : ℝ × V → V := fun p =>
    (vertical p).inverse (J.endo (e p.1 p.2)
      (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2)))) with hRdef
  set L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
    ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap) with hLdef
  set K : ℝ → V →L[ℝ] V := fun t =>
    -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse) with hKdef
  change ContDiffOn ℝ ∞ C {p : ℝ × V | ‖p.2‖ < r₀} at hC
  change ContDiffOn ℝ ∞ R₀ {p : ℝ × V | ‖p.2‖ < r₀} at hR
  change ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => C (t,v)) 1 ∧
    Function.Periodic (fun t : ℝ => R₀ (t,v)) 1 at hper
  change ∀ t : ℝ, C (t,0) = L t ∧ R₀ (t,0) = 0 at hcentre
  change ContDiff ℝ ∞ K at hK
  change ∀ t : ℝ, fderiv ℝ (fun v : V => R₀ (t,v)) 0 = K t at hDR
  have hball : IsOpen {p : ℝ × V | ‖p.2‖ < r₀} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have h0r : ‖(0 : V)‖ < r₀ := by rwa [norm_zero]
  have hzero : ContDiff ℝ ∞ (fun t : ℝ => ((t, 0) : ℝ × V)) := contDiff_id.prod contDiff_const
  have hL : ContDiff ℝ ∞ L := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => C (t, 0)) := by
      refine contDiff_iff_contDiffAt.2 fun t => ?_
      have h2 : ContDiffAt ℝ ∞ C ((t, 0) : ℝ × V) := hC.contDiffAt (hball.mem_nhds h0r)
      exact h2.comp t hzero.contDiffAt
    have h3 : (fun t : ℝ => C (t, 0)) = L := funext fun t => (hcentre t).1
    rwa [h3] at h1
  have hLper : Function.Periodic L 1 := by
    intro t
    rw [← (hcentre (t + 1)).1, ← (hcentre t).1]
    exact (hper 0 h0r).1 t
  have hKper : Function.Periodic K 1 := by
    intro t
    rw [← hDR (t + 1), ← hDR t]
    refine Filter.EventuallyEq.fderiv_eq ?_
    have h1 : ∀ᶠ v : V in 𝓝 0, ‖v‖ < r₀ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds h0r
    filter_upwards [h1] with v hv
    exact (hper v hv).2 t
  refine ⟨r₀, L, K, fun p => C p - L p.1, fun p => R₀ p - K p.1 p.2, hr₀, hr₀ρ, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hC.sub (hL.comp contDiff_fst).contDiffOn
  · exact hR.sub ((hK.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn
  · intro v hv
    constructor
    · intro t
      change C (t + 1, v) - L (t + 1) = C (t, v) - L t
      rw [hLper t]
      exact congrArg (· - L t) ((hper v hv).1 t)
    · intro t
      change R₀ (t + 1, v) - K (t + 1) v = R₀ (t, v) - K t v
      rw [hKper t]
      exact congrArg (· - K t v) ((hper v hv).2 t)
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · change C (t, 0) - L t = 0
      rw [(hcentre t).1, sub_self]
    · change R₀ (t, 0) - K t 0 = 0
      rw [(hcentre t).2, map_zero, sub_zero]
    · have h1 : ContDiffAt ℝ ∞ R₀ ((t, 0) : ℝ × V) := hR.contDiffAt (hball.mem_nhds h0r)
      have h2 : DifferentiableAt ℝ (fun v : V => R₀ (t, v)) 0 := by
        have h3 : ContDiff ℝ ∞ (fun v : V => ((t, v) : ℝ × V)) := contDiff_const.prod contDiff_id
        exact (h1.comp (0 : V) h3.contDiffAt).differentiableAt (by simp)
      have h4 : HasFDerivAt (fun v : V => R₀ (t, v) - K t v) (K t - K t) 0 := by
        have h5 := h2.hasFDerivAt
        rw [hDR t] at h5
        exact h5.sub (K t).hasFDerivAt
      rw [sub_self] at h4
      exact h4.fderiv
  · intro r _ ξ hcyl x hx
    have hbd : ‖ξ x‖ < r₀ := by
      have h1 := hcyl
      obtain ⟨-, -, h2, -⟩ := h1
      exact (h2 x (interior_subset hx)).2
    have heq := hpde r r₀ hr₀ hr₀ρ ξ hcyl x hx (hbij (x 0, ξ x) hbd)
    change fderiv ℝ ξ x (planeDir 1) + C (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) +
      R₀ (x 0, ξ x) = 0 at heq
    change fderiv ℝ ξ x (planeDir 1) + L (x 0) (fderiv ℝ ξ x (planeDir 0)) +
      K (x 0) (ξ x) + (C (x 0, ξ x) - L (x 0)) (fderiv ℝ ξ x (planeDir 0)) +
      (R₀ (x 0, ξ x) - K (x 0) (ξ x)) = 0
    rw [ContinuousLinearMap.sub_apply, ← heq]
    abel

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

end
