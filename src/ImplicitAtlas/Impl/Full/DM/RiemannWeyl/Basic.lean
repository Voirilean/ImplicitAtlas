import Mathlib

/-!
# Weyl's lemma for `∂̄` in the plane

A locally integrable function on an open `U ⊆ ℂ` with `∂̄ g = 0` in the sense of distributions
agrees almost everywhere with a holomorphic function (O. Forster, *Lectures on Riemann Surfaces*,
§19; Weyl 1940).

The proof avoids `L¹` limits: every smooth compactly supported kernel `ψ` makes `ψ ⋆ g`
holomorphic, a radial kernel `ρ` reproduces holomorphic functions (mean value property), hence
`ψ_ε ⋆ g = ψ_ε ⋆ (ρ ⋆ g)`, and letting `ε → 0` gives `g = ρ ⋆ g` almost everywhere.
-/

noncomputable section
open scoped Topology ContDiff Convolution
open MeasureTheory Metric Set Filter Complex Function

namespace ImplicitAtlas.Full.DM.Impl.RiemannWeyl

/-- Convolution with a smooth compactly supported kernel turns a weak solution of `∂̄ g = 0`
into a complex differentiable function. -/
theorem differentiableAt_convolution_of_weak {U K : Set ℂ} (g g1 : ℂ → ℂ)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, g z * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) = 0)
    (hg1 : LocallyIntegrable g1) (heq : ∀ w ∈ K, g1 w = g w) (hKU : K ⊆ U)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) {ε : ℝ} (hψs : tsupport ψ ⊆ closedBall 0 ε)
    (x : ℂ) (hx : closedBall x ε ⊆ K) :
    DifferentiableAt ℂ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g1) x := by
  have hc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
      ((subset_tsupport ψ).trans hψs)
  have h1 : ContDiff ℝ 1 ψ := contDiff_infty.1 hψ 1
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hD := hc.hasFDerivAt_convolution_left L h1 hg1 x
  set D : ℂ →L[ℝ] ℂ := (fderiv ℝ ψ ⋆[L.precompL ℂ, volume] g1) x with hDdef
  have hint : Integrable (fun t => (L.precompL ℂ) (fderiv ℝ ψ t) (g1 (x - t))) volume :=
    (hc.fderiv ℝ).convolutionExistsLeft (L.precompL ℂ) (h1.continuous_fderiv le_rfl) hg1 x
  -- the test function
  set φ : ℂ → ℂ := fun w => ((ψ (x - w) : ℝ) : ℂ) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    ofRealCLM.contDiff.comp (hψ.comp (contDiff_const.sub contDiff_id))
  have hsupp : support φ ⊆ closedBall x ε := by
    intro w hw
    have hne : ψ (x - w) ≠ 0 := fun e => hw (by simp [hφ, e])
    have := hψs (subset_tsupport ψ hne)
    rw [mem_closedBall_zero_iff, norm_sub_rev, ← dist_eq_norm] at this
    exact this
  have hts : tsupport φ ⊆ closedBall x ε := closure_minimal hsupp isClosed_ball
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) hsupp
  have hzero := h φ hφs hφc (hts.trans (hx.trans hKU))
  have hfd : ∀ w v : ℂ, fderiv ℝ φ w v = -((fderiv ℝ ψ (x - w) v : ℝ) : ℂ) := by
    intro w v
    have e : HasFDerivAt φ (ofRealCLM.comp ((fderiv ℝ ψ (x - w)).comp
        (-(ContinuousLinearMap.id ℝ ℂ)))) w :=
      ofRealCLM.hasFDerivAt.comp w
        (((h1.differentiable le_rfl (x - w)).hasFDerivAt).comp w ((hasFDerivAt_id w).const_sub x))
    rw [e.fderiv]
    simp
  -- derivative in the direction `v`
  have hA : ∀ v : ℂ, Integrable (fun w => (fderiv ℝ ψ (x - w) v) • g1 w) volume ∧
      D v = ∫ w, (fderiv ℝ ψ (x - w) v) • g1 w := by
    intro v
    have hv : Integrable (fun t => (fderiv ℝ ψ t v) • g1 (x - t)) volume := by
      have := (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hint
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp [ContinuousLinearMap.precompL_apply, hL]
    refine ⟨?_, ?_⟩
    · refine (hv.comp_sub_left x).congr (Eventually.of_forall fun w => ?_)
      simp only [sub_sub_cancel]
    · have e1 : D v = ∫ t, (fderiv ℝ ψ t v) • g1 (x - t) := by
        rw [hDdef, convolution_def, ContinuousLinearMap.integral_apply hint]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp [ContinuousLinearMap.precompL_apply, hL]
      rw [e1, ← integral_sub_left_eq_self (fun t => (fderiv ℝ ψ t v) • g1 (x - t)) volume x]
      simp only [sub_sub_cancel]
  have hsum : D 1 + I * D I = 0 := by
    have hpt : ∀ w, g w * (fderiv ℝ φ w 1 + I * fderiv ℝ φ w I) =
        -((fderiv ℝ ψ (x - w) 1) • g1 w + I * ((fderiv ℝ ψ (x - w) I) • g1 w)) := by
      intro w
      rw [hfd, hfd]
      by_cases hw : w ∈ closedBall x ε
      · rw [heq w (hx hw), Complex.real_smul, Complex.real_smul]
        ring
      · have h0 : fderiv ℝ ψ (x - w) = 0 := by
          by_contra hne
          have := hψs (support_fderiv_subset ℝ hne)
          rw [mem_closedBall_zero_iff, norm_sub_rev, ← dist_eq_norm] at this
          exact hw this
        simp [h0]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_neg,
      integral_add (hA 1).1 ((hA I).1.const_mul I), integral_mul_left, neg_eq_zero,
      ← (hA 1).2, ← (hA I).2] at hzero
    exact hzero
  have hDI : D I = I * D 1 := by
    have := congrArg (fun z => I * z) hsum
    simp only [mul_add, mul_zero, ← mul_assoc, I_mul_I, neg_one_mul] at this
    linear_combination (-1 : ℂ) * this
  refine (differentiableAt_iff_restrictScalars ℝ hD.differentiableAt).2
    ⟨(1 : ℂ →L[ℂ] ℂ).smulRight (D 1), ?_⟩
  rw [hD.fderiv]
  ext1 v
  change v • D 1 = D v
  have e : v = v.re • (1 : ℂ) + v.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
  have e2 : D v = v.re • D 1 + v.im • D I := by
    conv_lhs => rw [e]
    rw [D.map_add, D.map_smul, D.map_smul]
  rw [e2, hDI, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  have e3 : ((v.re : ℂ) * D 1 + (v.im : ℂ) * (I * D 1)) = ((v.re : ℂ) + v.im * I) * D 1 := by ring
  rw [e3, re_add_im]

/-- The mean value property for a radial kernel of total mass one. -/
theorem radial_mean (ρ : ℂ → ℝ) (hρc : Continuous ρ) (hρi : Integrable ρ) {r : ℝ}
    (hρs : support ρ ⊆ closedBall 0 r) (hρ1 : ∫ w, ρ w = 1)
    (hrad : ∀ a w : ℂ, ‖a‖ = 1 → ρ (a * w) = ρ w)
    (f : ℂ → ℂ) (hf : Continuous f) (z : ℂ)
    (hd : ∀ y ∈ closedBall z r, DifferentiableAt ℂ f y) :
    ∫ w, ρ w • f (z - w) = f z := by
  set M : ℂ := ∫ w, ρ w • f (z - w) with hM
  set P : ℝ → ℂ → ℂ := fun θ w => ρ w • f (z - exp (θ * I) * w) with hP
  have hrot : ∀ θ : ℝ, ∫ w, P θ w = M := by
    intro θ
    set a : Circle := Circle.exp θ with ha
    have hm := (rotation a).toHomeomorph.measurableEmbedding
    have := (rotation a).measurePreserving.integral_comp hm (fun w => ρ w • f (z - w))
    rw [hM, ← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hn : ‖(a : ℂ)‖ = 1 := norm_eq_of_mem_sphere a
    simp only [hP, rotation_apply]
    rw [hrad _ _ hn]
    rfl
  have hcirc : ∀ w : ℂ, ∫ θ in (0 : ℝ)..2 * Real.pi, P θ w = (2 * Real.pi) • (ρ w • f z) := by
    intro w
    by_cases hw : ρ w = 0
    · simp [hP, hw]
    have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 (hρs hw)
    set F : ℂ → ℂ := fun ζ => f (z - ζ * w) with hF
    have hFd : DifferentiableOn ℂ F (closedBall 0 1) := by
      intro ζ hζ
      have hmem : z - ζ * w ∈ closedBall z r := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul]
        calc ‖ζ‖ * ‖w‖ ≤ 1 * r :=
              mul_le_mul (mem_closedBall_zero_iff.1 hζ) hwr (norm_nonneg _) zero_le_one
          _ = r := one_mul r
      exact ((hd _ hmem).comp ζ (by fun_prop)).differentiableWithinAt
    have hC := hFd.circleIntegral_sub_inv_smul (mem_ball_self one_pos)
    have e1 : (∮ ζ in C(0, 1), (ζ - 0)⁻¹ • F ζ) =
        I • ∫ θ in (0 : ℝ)..2 * Real.pi, F (exp (θ * I)) := by
      rw [circleIntegral, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hc0 : circleMap 0 1 θ = exp (θ * I) := by simp [circleMap]
      simp only [deriv_circleMap, hc0, sub_zero, smul_eq_mul]
      field_simp [exp_ne_zero]
      ring
    rw [e1] at hC
    have e2 : ∫ θ in (0 : ℝ)..2 * Real.pi, F (exp (θ * I)) = (2 * Real.pi) • f z := by
      have hF0 : F 0 = f z := by simp [hF]
      rw [hF0, smul_eq_mul, smul_eq_mul] at hC
      rw [Complex.real_smul]
      apply mul_left_cancel₀ I_ne_zero
      rw [hC]
      push_cast
      ring
    have e3 : ∫ θ in (0 : ℝ)..2 * Real.pi, P θ w =
        ρ w • ∫ θ in (0 : ℝ)..2 * Real.pi, F (exp (θ * I)) :=
      intervalIntegral.integral_smul (ρ w) (fun θ : ℝ => F (exp (θ * I)))
    rw [e3, e2, smul_comm]
  -- exchange the two integrals
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hf.continuousOn
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hPc : Continuous (uncurry P) := by
    simp only [hP, Function.uncurry_def]
    fun_prop
  have hPi : Integrable (uncurry P)
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume : Measure ℂ)) := by
    have hb : Integrable (fun p : ℝ × ℂ => (1 : ℝ) * (‖ρ p.2‖ * C))
        ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume : Measure ℂ)) :=
      Integrable.prod_mul (integrable_const (1 : ℝ)) (hρi.norm.mul_const C)
    refine hb.mono' hPc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rcases p with ⟨θ, w⟩
    change ‖ρ w • f (z - exp (θ * I) * w)‖ ≤ 1 * (‖ρ w‖ * C)
    rw [one_mul, norm_smul]
    by_cases hw : ρ w = 0
    · simp [hw]
    have hwr : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 (hρs hw)
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      norm_exp_ofReal_mul_I, one_mul]
    exact hwr
  have hsw : ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ w, P θ w =
      ∫ w, ∫ θ in (0 : ℝ)..2 * Real.pi, P θ w := by
    simp only [intervalIntegral.integral_of_le hπ]
    exact integral_integral_swap hPi
  simp only [hrot, hcirc] at hsw
  rw [intervalIntegral.integral_const, sub_zero, integral_smul, integral_smul_const, hρ1,
    one_smul] at hsw
  exact smul_right_injective ℂ (by positivity : (2 * Real.pi) ≠ 0) hsw

/-- Two compactly supported continuous kernels may be applied in either order. -/
theorem convolution_comm_kernels (ρ ψ : ℂ → ℝ) (hρc : Continuous ρ) (hρi : Integrable ρ)
    (hψc : Continuous ψ) {C : ℝ} (hC : ∀ w, ‖ψ w‖ ≤ C)
    (g1 : ℂ → ℂ) (hg1 : Integrable g1) (z : ℂ) :
    ∫ w, ρ w • ∫ u, ψ u • g1 (z - w - u) = ∫ u, ψ u • ∫ w, ρ w • g1 (z - u - w) := by
  have hsh : MeasurePreserving (fun p : ℂ × ℂ => (p.1, z - (p.1 + p.2)))
      ((volume : Measure ℂ).prod volume) ((volume : Measure ℂ).prod volume) :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume z)).comp
      (measurePreserving_prod_add volume volume)
  have hH : Integrable (fun q : ℂ × ℂ => ρ q.1 • ψ (z - q.1 - q.2) • g1 q.2)
      ((volume : Measure ℂ).prod volume) := by
    have hb : Integrable (fun q : ℂ × ℂ => (‖ρ q.1‖ * C) * ‖g1 q.2‖)
        ((volume : Measure ℂ).prod volume) :=
      Integrable.prod_mul (hρi.norm.mul_const C) hg1.norm
    refine hb.mono' ?_ (Eventually.of_forall fun q => ?_)
    · have c1 : Continuous (fun q : ℂ × ℂ => ρ q.1) := hρc.comp continuous_fst
      have c2 : Continuous (fun q : ℂ × ℂ => ψ (z - q.1 - q.2)) := by fun_prop
      exact c1.aestronglyMeasurable.smul
        (c2.aestronglyMeasurable.smul hg1.aestronglyMeasurable.snd)
    · rw [norm_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) (norm_nonneg _)
  have hF : Integrable (uncurry fun w u : ℂ => ρ w • ψ u • g1 (z - w - u))
      ((volume : Measure ℂ).prod volume) := by
    refine ((hsh.integrable_comp hH.aestronglyMeasurable).2 hH).congr (Eventually.of_forall fun p => ?_)
    rcases p with ⟨w, u⟩
    change ρ w • ψ (z - w - (z - (w + u))) • g1 (z - (w + u)) = ρ w • ψ u • g1 (z - w - u)
    rw [show z - w - (z - (w + u)) = u by ring, show z - (w + u) = z - w - u by ring]
  calc ∫ w, ρ w • ∫ u, ψ u • g1 (z - w - u)
      = ∫ w, ∫ u, ρ w • ψ u • g1 (z - w - u) := by
        simp only [integral_smul]
    _ = ∫ u, ∫ w, ρ w • ψ u • g1 (z - w - u) := integral_integral_swap hF
    _ = ∫ u, ψ u • ∫ w, ρ w • g1 (z - u - w) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only
        rw [smul_comm, show z - w - u = z - u - w by ring]

/-- Weyl's lemma on a disc. -/
theorem weyl_local (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : LocallyIntegrableOn g U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, g z * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) = 0)
    (z0 : ℂ) (hz0 : z0 ∈ U) :
    ∃ r > 0, ∃ G : ℂ → ℂ, ball z0 r ⊆ U ∧ DifferentiableOn ℂ G (ball z0 r) ∧
      g =ᵐ[volume.restrict (ball z0 r)] G := by
  obtain ⟨R0, hR0, hb⟩ := Metric.isOpen_iff.1 hU z0 hz0
  set R : ℝ := R0 / 2 with hR
  have hRpos : 0 < R := by positivity
  have hKU : closedBall z0 R ⊆ U :=
    (closedBall_subset_ball (by rw [hR]; linarith)).trans hb
  set r : ℝ := R / 4 with hr
  have hrpos : 0 < r := by positivity
  set g1 : ℂ → ℂ := (closedBall z0 R).indicator g with hg1def
  have hg1 : Integrable g1 :=
    (hg.integrableOn_compact_subset hKU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have heq : ∀ w ∈ closedBall z0 R, g1 w = g w := fun w hw => indicator_of_mem hw g
  -- the radial kernel
  set ρ0 : ℂ → ℝ := fun w => expNegInvGlue (r ^ 2 - ‖w‖ ^ 2) with hρ0
  have hρ0s : ContDiff ℝ ∞ ρ0 :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hρ0supp : support ρ0 ⊆ closedBall 0 r := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    refine hw (expNegInvGlue.zero_of_nonpos ?_)
    have : r ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hrpos.le (not_le.1 hlt).le 2
    linarith
  have hρ0c : HasCompactSupport ρ0 :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hρ0supp
  have hc0 : 0 < ∫ w, ρ0 w := by
    refine hρ0s.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) hρ0c
      (fun w => expNegInvGlue.nonneg _) (ne_of_gt (expNegInvGlue.pos_of_pos ?_))
    rw [norm_zero]
    nlinarith
  set ρ : ℂ → ℝ := fun w => (∫ w, ρ0 w)⁻¹ * ρ0 w with hρdef
  have hρs : ContDiff ℝ ∞ ρ := contDiff_const.mul hρ0s
  have hρsupp : support ρ ⊆ closedBall 0 r := fun w hw =>
    hρ0supp (right_ne_zero_of_mul hw)
  have hρt : tsupport ρ ⊆ closedBall 0 r := closure_minimal hρsupp isClosed_ball
  have hρi : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hρsupp)
  have hρ1 : ∫ w, ρ w = 1 := by
    rw [hρdef, integral_mul_left, inv_mul_cancel₀ hc0.ne']
  have hrad : ∀ a w : ℂ, ‖a‖ = 1 → ρ (a * w) = ρ w := by
    intro a w ha
    simp only [hρdef, hρ0, norm_mul, ha, one_mul]
  set G : ℂ → ℂ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g1 with hG
  have hGc : Continuous G :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      hρsupp).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρs.continuous
      hg1.locallyIntegrable
  have hsub : ∀ x ∈ ball z0 r, closedBall x r ⊆ closedBall z0 R := by
    intro x hx
    refine closedBall_subset_closedBall' ?_
    rw [mem_ball] at hx
    rw [hr] at hx ⊢
    linarith
  have hGd : DifferentiableOn ℂ G (ball z0 r) := fun x hx =>
    (differentiableAt_convolution_of_weak g g1 h hg1.locallyIntegrable heq hKU ρ hρs hρt x
      (hsub x hx)).differentiableWithinAt
  refine ⟨r, hrpos, G, (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by rw [hr]; linarith))).trans hKU, hGd, ?_⟩
  -- the mollifiers
  set φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨r / (2 * (n + 1)), r / (n + 1), by positivity,
      div_lt_div_of_pos_left hrpos (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])⟩ with hφ
  have hout : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 (r * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp [hφ, div_eq_mul_inv]
  have hratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := by
    refine Eventually.of_forall fun n => le_of_eq ?_
    change r / (n + 1) = 2 * (r / (2 * (n + 1)))
    field_simp
    ring
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure ℂ)) (φ := φ) (l := atTop) hout hratio hg1.locallyIntegrable
  have hlim : ∀ x ∈ ball z0 r, ∀ n : ℕ,
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g1) x =
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x := by
    intro x hx n
    set ψ : ℂ → ℝ := (φ n).normed volume with hψ
    set F : ℂ → ℂ := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g1 with hF
    have hψs : ContDiff ℝ ∞ ψ := (φ n).contDiff_normed
    have hε : (φ n).rOut ≤ r := by
      change r / (n + 1) ≤ r
      exact div_le_self hrpos.le (by linarith [n.cast_nonneg (α := ℝ)])
    have hψt : tsupport ψ ⊆ closedBall 0 (φ n).rOut := (φ n).tsupport_normed_eq.subset
    have hψc : HasCompactSupport ψ := (φ n).hasCompactSupport_normed
    have hFc : Continuous F := hψc.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hg1.locallyIntegrable
    have hFd : ∀ y ∈ closedBall x r, DifferentiableAt ℂ F y := by
      intro y hy
      refine differentiableAt_convolution_of_weak g g1 h hg1.locallyIntegrable heq hKU ψ hψs
        hψt y ?_
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hy
      rw [mem_ball] at hx
      have := dist_triangle y x z0
      rw [hr] at hy hx hε
      linarith
    have hm := radial_mean ρ hρs.continuous hρi hρsupp hρ1 hrad F hFc x hFd
    obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous (φ n).continuous_normed
    have hsw := convolution_comm_kernels ρ ψ hρs.continuous hρi (φ n).continuous_normed
      hC g1 hg1 x
    have e1 : ∀ w, F (x - w) = ∫ u, ψ u • g1 (x - w - u) := fun w => by
      rw [hF, convolution_def]; simp only [ContinuousLinearMap.lsmul_apply]
    have e2 : ∀ u, G (x - u) = ∫ w, ρ w • g1 (x - u - w) := fun u => by
      rw [hG, convolution_def]; simp only [ContinuousLinearMap.lsmul_apply]
    rw [← hm]
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, e1, e2]
    exact hsw
  refine (ae_restrict_iff' measurableSet_ball).2 ?_
  filter_upwards [hae] with x hx hxb
  have h1 : Tendsto (fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x)
      atTop (𝓝 (G x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure ℂ)) hout hGc x
  have h2 : g1 x = G x :=
    tendsto_nhds_unique (hx.congr fun n => hlim x hxb n) h1
  have hxK : x ∈ closedBall z0 R := hsub x hxb (mem_closedBall_self hrpos.le)
  rw [← heq x hxK, h2]

/-- **Weyl's lemma** for `∂̄` on an open subset of the plane. -/
theorem weylHolomorphic (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : LocallyIntegrableOn g U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, g z * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ g =ᵐ[volume.restrict U] G := by
  choose r hr G hsub hd hae using fun z : U => weyl_local U hU g hg h z.1 z.2
  classical
  set H : ℂ → ℂ := fun w => if hw : w ∈ U then G ⟨w, hw⟩ w else 0 with hH
  have key : ∀ z : U, EqOn H (G z) (ball z.1 (r z)) := by
    intro z w hw
    have hwU : w ∈ U := hsub z hw
    set z' : U := ⟨w, hwU⟩ with hz'
    have hopen : IsOpen (ball z.1 (r z) ∩ ball w (r z')) := isOpen_ball.inter isOpen_ball
    have e : G z' =ᵐ[volume.restrict (ball z.1 (r z) ∩ ball w (r z'))] G z := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right : ball z.1 (r z) ∩ ball w (r z') ⊆ ball w (r z')) (hae z')
      have a2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : ball z.1 (r z) ∩ ball w (r z') ⊆ ball z.1 (r z)) (hae z)
      filter_upwards [a1, a2] with y h1 h2
      rw [← h1, h2]
    have := Measure.eqOn_open_of_ae_eq e hopen
      ((hd z').continuousOn.mono inter_subset_right)
      ((hd z).continuousOn.mono inter_subset_left)
    change (if hw' : w ∈ U then G ⟨w, hw'⟩ w else 0) = G z w
    rw [dif_pos hwU]
    exact this ⟨hw, mem_ball_self (hr z')⟩
  refine ⟨H, fun w hw => ?_, ?_⟩
  · set z : U := ⟨w, hw⟩ with hz
    have hn : ball w (r z) ∈ 𝓝 w := ball_mem_nhds w (hr z)
    have hdz : DifferentiableAt ℂ (G z) w := (hd z).differentiableAt hn
    exact (hdz.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hn (key z))).differentiableWithinAt
  · obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : U => ball z.1 (r z)) (fun _ => isOpen_ball)
    have hcover : U ⊆ ⋃ z ∈ T, ball z.1 (r z) := by
      intro w hw
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hr _)⟩
    refine ae_restrict_of_ae_restrict_of_subset hcover ?_
    refine (ae_restrict_biUnion_iff _ hT _).2 fun z _ => ?_
    refine (hae z).trans ?_
    exact (ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun w hw => (key z hw).symm)

end ImplicitAtlas.Full.DM.Impl.RiemannWeyl
end
