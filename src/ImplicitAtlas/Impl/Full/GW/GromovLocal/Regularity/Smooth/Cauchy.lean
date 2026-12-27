import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Beurling
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Cauchy transform and the `∂̄` solution operator on compactly supported Hölder maps
-/

noncomputable section
open Set Metric Complex MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {n : ℕ} {β C R : ℝ} {w : ℂ → Cn n}

/-- The Cauchy transform. -/
def cauchy (w : ℂ → Cn n) (z : ℂ) : Cn n := (Real.pi : ℂ)⁻¹ • ∫ ζ, ζ⁻¹ • w (z - ζ)

theorem locallyIntegrable_inv : LocallyIntegrable (fun ζ : ℂ => ζ⁻¹) := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0:ℂ)
  have hr' : 0 < max r 1 := lt_max_of_lt_right one_pos
  have h1 := (near_rpow (r := max r 1) (s := -1) hr' (by norm_num)).1
  refine h1.integrableOn.mono' measurable_inv.aestronglyMeasurable ?_
  refine (ae_restrict_mem hK.isClosed.measurableSet).mono fun ζ hζ => ?_
  have h2 : ‖ζ‖ ∈ Iio (max r 1) := lt_of_lt_of_le (mem_ball_zero_iff.1 (hr hζ)) (le_max_left _ _)
  rw [indicator_of_mem h2, norm_inv, Real.rpow_neg_one]

theorem norm_pi_inv : ‖(Real.pi : ℂ)⁻¹‖ = Real.pi⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem exists_adm_of_compact {h : ℂ → Cn n} (h1 : ContDiff ℝ 1 h) (h2 : HasCompactSupport h) :
    ∃ C R, Adm (1/2) h C R := by
  obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact h1 h2
  obtain ⟨R0, hR0⟩ := h2.isCompact.isBounded.subset_closedBall (0:ℂ)
  refine ⟨2 * M + L, max R0 1, by norm_num, by norm_num, le_max_right _ _,
    holBd_of_lip (by norm_num) (by norm_num) hM hL hb hl, fun z hz => ?_⟩
  refine image_eq_zero_of_nmem_tsupport fun h3 => ?_
  have := mem_closedBall_zero_iff.1 (hR0 h3)
  linarith [le_max_left R0 1]

/-! ### Integration by parts against the regularised Cauchy kernel -/

/-- The derivative of `mker ε` in direction `v`. -/
def mkerD (ε : ℝ) (v ζ : ℂ) : ℂ :=
  conj v * (((‖ζ‖ ^ 2 + ε ^ 2)⁻¹ : ℝ) : ℂ) -
    conj ζ * ((2 * inner (𝕜 := ℝ) ζ v / (‖ζ‖ ^ 2 + ε ^ 2) ^ 2 : ℝ) : ℂ)

theorem hasFDerivAt_mker {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (mker ε) L ζ ∧ ∀ v, L v = mkerD ε v ζ := by
  have h0 : ‖ζ‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun x : ℂ => ‖x‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ ζ) ζ :=
    (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.add_const _
  have h2 := (hasDerivAt_inv h0).comp_hasFDerivAt ζ h1
  have h3 := (ofRealCLM.hasFDerivAt).comp ζ h2
  have h4 := (conjCLE.toContinuousLinearMap).hasFDerivAt (x := ζ)
  have h5 := h4.mul h3
  refine ⟨_, h5.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_), fun v => ?_⟩
  · show conj x / ((‖x‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) = conj x * (((‖x‖ ^ 2 + ε ^ 2)⁻¹ : ℝ) : ℂ)
    rw [ofReal_inv, div_eq_mul_inv]
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
      ContinuousLinearMap.coe_comp', Pi.smul_apply, Function.comp_apply, ofRealCLM_apply,
      innerSL_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, smul_eq_mul, nsmul_eq_mul,
      Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat]
    unfold mkerD
    push_cast
    ring

theorem differentiable_mker {ε : ℝ} (hε : 0 < ε) : Differentiable ℝ (mker ε) := fun ζ => by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_mker hε ζ
  exact hL.differentiableAt

theorem fderiv_mker {ε : ℝ} (hε : 0 < ε) (ζ v : ℂ) : fderiv ℝ (mker ε) ζ v = mkerD ε v ζ := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_mker hε ζ
  rw [hL.fderiv, hv]

theorem continuous_mkerD {ε : ℝ} (hε : 0 < ε) (v : ℂ) : Continuous (mkerD ε v) := by
  have hr : ∀ ζ : ℂ, ‖ζ‖ ^ 2 + ε ^ 2 ≠ 0 := fun ζ => by positivity
  have c0 : Continuous fun ζ : ℂ => ‖ζ‖ ^ 2 + ε ^ 2 := (continuous_norm.pow 2).add continuous_const
  have c1 : Continuous fun ζ : ℂ => inner (𝕜 := ℝ) ζ v := continuous_id.inner continuous_const
  have c2 : Continuous fun ζ : ℂ => 2 * inner (𝕜 := ℝ) ζ v / (‖ζ‖ ^ 2 + ε ^ 2) ^ 2 :=
    (continuous_const.mul c1).div (c0.pow 2) fun ζ => pow_ne_zero 2 (hr ζ)
  exact (continuous_const.mul (continuous_ofReal.comp (c0.inv₀ hr))).sub
    (continuous_conj.mul (continuous_ofReal.comp c2))

theorem mker_dbar_alg (a b c r e : ℂ) (hr : r ≠ 0) (h : c * (a + b * I) = r - e ^ 2) :
    (1 * r⁻¹ - c * (2 * a / r ^ 2)) + I * ((-I) * r⁻¹ - c * (2 * b / r ^ 2)) =
      2 * (e ^ 2 / r ^ 2) := by
  have h1 : (1 * r⁻¹ - c * (2 * a / r ^ 2)) + I * ((-I) * r⁻¹ - c * (2 * b / r ^ 2)) =
      r⁻¹ - I * I * r⁻¹ - 2 * (c * (a + b * I)) / r ^ 2 := by ring
  rw [h1, I_mul_I, h]
  field_simp
  ring

theorem inner_one_real (ζ : ℂ) : inner (𝕜 := ℝ) ζ (1:ℂ) = ζ.re := by
  simp [Complex.inner]

theorem inner_I_real (ζ : ℂ) : inner (𝕜 := ℝ) ζ I = ζ.im := by
  simp [Complex.inner]

theorem mkerD_add {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) : mkerD ε 1 ζ + I * mkerD ε I ζ =
    ((2 * (ε ^ 2 / (‖ζ‖ ^ 2 + ε ^ 2) ^ 2) : ℝ) : ℂ) := by
  have h0 : ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h1 : conj ζ * ((ζ.re : ℂ) + (ζ.im : ℂ) * I) =
      ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) - (ε : ℂ) ^ 2 := by
    rw [re_add_im, mul_comm, Complex.mul_conj', ofReal_add, ofReal_pow, ofReal_pow,
      add_sub_cancel_right]
  have key := mker_dbar_alg _ _ _ _ _ h0 h1
  have e1 : mkerD ε 1 ζ = 1 * ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ)⁻¹ -
      conj ζ * (2 * (ζ.re : ℂ) / ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ 2) := by
    unfold mkerD
    rw [inner_one_real, map_one, ofReal_inv, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  have e2 : mkerD ε I ζ = (-I) * ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ)⁻¹ -
      conj ζ * (2 * (ζ.im : ℂ) / ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ 2) := by
    unfold mkerD
    rw [inner_I_real, conj_I, ofReal_inv, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  rw [e1, e2, key, ofReal_mul, ofReal_div, ofReal_pow, ofReal_pow, ofReal_ofNat]

theorem mkerD_sub {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) : mkerD ε 1 ζ - I * mkerD ε I ζ =
    -(2 * kker ε ζ) := by
  have h2 : conj ζ = (ζ.re : ℂ) - (ζ.im : ℂ) * I := by
    refine Complex.ext ?_ ?_ <;> simp
  have h3 : ∀ a b c r : ℂ, c = a - b * I →
      (1 * r⁻¹ - c * (2 * a / r ^ 2)) - I * ((-I) * r⁻¹ - c * (2 * b / r ^ 2)) =
        -(2 * (c / r) ^ 2) := by
    intro a b c r hc
    have h4 : (1 * r⁻¹ - c * (2 * a / r ^ 2)) - I * ((-I) * r⁻¹ - c * (2 * b / r ^ 2)) =
        r⁻¹ + I * I * r⁻¹ - 2 * (c * (a - b * I)) / r ^ 2 := by ring
    rw [h4, I_mul_I, ← hc]
    ring
  have key := h3 _ _ _ ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) h2
  have e1 : mkerD ε 1 ζ = 1 * ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ)⁻¹ -
      conj ζ * (2 * (ζ.re : ℂ) / ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ 2) := by
    unfold mkerD
    rw [inner_one_real, map_one, ofReal_inv, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  have e2 : mkerD ε I ζ = (-I) * ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ)⁻¹ -
      conj ζ * (2 * (ζ.im : ℂ) / ((‖ζ‖ ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ 2) := by
    unfold mkerD
    rw [inner_I_real, conj_I, ofReal_inv, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  rw [e1, e2, key]
  rfl

theorem integrable_cont {f : ℂ → Cn n} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable f := hc.integrable_of_hasCompactSupport hs

theorem ibp_mker {ε : ℝ} (hε : 0 < ε) {h : ℂ → Cn n} (h1 : ContDiff ℝ 1 h)
    (h2 : HasCompactSupport h) (e : ℂ) :
    ∫ ζ, mker ε ζ • pd e h ζ = -∫ ζ, mkerD ε e ζ • h ζ := by
  have c1 : Continuous (mker ε) := (differentiable_mker hε).continuous
  have c2 := continuous_mkerD hε e
  have c3 : Continuous (pd e h) := (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have c4 : HasCompactSupport (pd e h) := hasCompactSupport_pd h2 e
  have hf : (fun ζ => fderiv ℝ (mker ε) ζ e • h ζ) = fun ζ => mkerD ε e ζ • h ζ := by
    funext ζ
    rw [fderiv_mker hε]
  have i1 : Integrable (fun ζ => fderiv ℝ (mker ε) ζ e • h ζ) := by
    rw [hf]
    exact integrable_cont (c2.smul h1.continuous) h2.smul_left
  have i2 : Integrable (fun ζ => mker ε ζ • fderiv ℝ h ζ e) :=
    integrable_cont (c1.smul c3) c4.smul_left
  have i3 : Integrable (fun ζ => mker ε ζ • h ζ) :=
    integrable_cont (c1.smul h1.continuous) h2.smul_left
  have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (v := e)
    i1 i2 i3 (differentiable_mker hε) (h1.differentiable le_rfl)
  rw [hf] at this
  exact this

theorem tendsto_mker (ζ : ℂ) :
    Tendsto (fun k : ℕ => mker (1 / ((k:ℝ) + 1)) ζ) atTop (𝓝 (mker 0 ζ)) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [mker]
  have hc : ContinuousAt (fun ε : ℝ => mker ε ζ) 0 := by
    refine continuousAt_const.div
      (continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).continuousAt ?_
    exact ofReal_ne_zero.2 (by have := norm_pos_iff.2 hζ; positivity)
  exact hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

theorem integrable_inv_smul {F : ℂ → Cn n} (hc : Continuous F) (hs : HasCompactSupport F) (z : ℂ) :
    Integrable (fun ζ : ℂ => ζ⁻¹ • F (z - ζ)) :=
  hs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℂ) locallyIntegrable_inv hc z

theorem tendsto_int_mker {F : ℂ → Cn n} (hc : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun k : ℕ => ∫ ζ, mker (1 / ((k:ℝ) + 1)) ζ • F ζ) atTop (𝓝 (∫ ζ, ζ⁻¹ • F ζ)) := by
  have e : (∫ ζ, ζ⁻¹ • F ζ) = ∫ ζ, mker 0 ζ • F ζ := by simp only [mker_zero]
  rw [e]
  have hb : Integrable (fun ζ : ℂ => ‖ζ‖⁻¹ * ‖F ζ‖) := by
    have h1 : Integrable (fun ζ : ℂ => ζ⁻¹ • F ζ) := by
      have h2 := integrable_inv_smul (F := fun x => F (-x)) (hc.comp continuous_neg)
        (hs.comp_homeomorph (Homeomorph.neg ℂ)) 0
      simpa only [zero_sub, neg_neg] using h2
    refine h1.norm.congr (Eventually.of_forall fun ζ => ?_)
    show ‖ζ⁻¹ • F ζ‖ = _
    rw [norm_smul, norm_inv]
  refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) hb
    (fun k => Eventually.of_forall fun ζ => ?_)
    (Eventually.of_forall fun ζ => (tendsto_mker ζ).smul_const _)
  · exact ((measurable_mker _).aestronglyMeasurable).smul hc.aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_mker_le_inv _ _) (norm_nonneg _)

theorem integral_japan : Integrable (fun η : ℂ => ((‖η‖ ^ 2 + 1) ^ 2)⁻¹) ∧
    ∫ η : ℂ, ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ = Real.pi := by
  have h1 : ∫ y in Ioi (0:ℝ), y * ((y ^ 2 + 1) ^ 2)⁻¹ = 1 / 2 := by
    have hd : ∀ y ∈ Ici (0:ℝ),
        HasDerivAt (fun y : ℝ => -(2 * (y ^ 2 + 1))⁻¹) (y * ((y ^ 2 + 1) ^ 2)⁻¹) y := by
      intro y _
      have h0 : 2 * (y ^ 2 + 1) ≠ 0 := by positivity
      have := ((((hasDerivAt_pow 2 y).add_const 1).const_mul 2).inv h0).neg
      refine this.congr_deriv ?_
      push_cast
      field_simp
      ring
    have ht : Tendsto (fun y : ℝ => -(2 * (y ^ 2 + 1))⁻¹) atTop (𝓝 0) := by
      rw [← neg_zero]
      refine (Tendsto.inv_tendsto_atTop ?_).neg
      exact Tendsto.const_mul_atTop two_pos
        (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y hy => ?_) ht]
    · norm_num
    · have : (0:ℝ) < y := hy
      positivity
  have h2 : ∫ η : ℂ, ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ = Real.pi := by
    rw [radial_integral (fun y => ((y ^ 2 + 1) ^ 2)⁻¹), h1]
    ring
  exact ⟨Integrable.of_integral_ne_zero (by rw [h2]; exact Real.pi_ne_zero), h2⟩

theorem tendsto_int_delta {h : ℂ → Cn n} (hc : Continuous h) (hs : HasCompactSupport h) :
    Tendsto (fun k : ℕ => ∫ ζ, ((2 * ((1 / ((k:ℝ) + 1)) ^ 2 /
        (‖ζ‖ ^ 2 + (1 / ((k:ℝ) + 1)) ^ 2) ^ 2) : ℝ) : ℂ) • h ζ) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ) • h 0)) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have e1 : ∀ ε : ℝ, 0 < ε →
      ∫ ζ, ((2 * (ε ^ 2 / (‖ζ‖ ^ 2 + ε ^ 2) ^ 2) : ℝ) : ℂ) • h ζ =
        ∫ η, ((2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ : ℝ) : ℂ) • h (ε • η) := by
    intro ε hε
    set g : ℂ → Cn n := fun ζ => ((2 * (ε ^ 2 / (‖ζ‖ ^ 2 + ε ^ 2) ^ 2) : ℝ) : ℂ) • h ζ with hg
    have h1 := Measure.integral_comp_smul (volume : Measure ℂ) g ε
    rw [Complex.finrank_real_complex, _root_.abs_of_nonneg (by positivity)] at h1
    have h2 : ∫ ζ, g ζ = (ε ^ 2) • ∫ η, g (ε • η) := by
      rw [h1, smul_inv_smul₀ (pow_ne_zero 2 hε.ne')]
    rw [h2, ← integral_smul]
    congr 1
    funext η
    have h3 : ‖ε • η‖ = ε * ‖η‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
    simp only [hg, h3]
    rw [← Complex.coe_smul (ε ^ 2), smul_smul, ← ofReal_mul]
    congr 2
    have h4 : ‖η‖ ^ 2 + 1 ≠ 0 := by positivity
    have h5 : (ε * ‖η‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖η‖ ^ 2 + 1) := by ring
    rw [h5]
    field_simp
    ring
  have hj := integral_japan
  have e2 : ((2 * Real.pi : ℝ) : ℂ) • h 0 =
      ∫ η : ℂ, ((2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ : ℝ) : ℂ) • h 0 := by
    rw [integral_smul_const]
    congr 1
    have h5 : ∫ η : ℂ, 2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ = 2 * Real.pi := by
      rw [integral_mul_left, hj.2]
    rw [← h5]
    exact (integral_ofReal (𝕜 := ℂ) (f := fun η : ℂ => 2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹)).symm
  rw [e2]
  have e3 : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  simp only [fun k => e1 _ (e3 k)]
  have cj : Continuous fun η : ℂ => ((2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ : ℝ) : ℂ) := by
    refine continuous_ofReal.comp (continuous_const.mul (Continuous.inv₀ ?_ fun η => ?_))
    · exact ((continuous_norm.pow 2).add continuous_const).pow 2
    · positivity
  refine tendsto_integral_of_dominated_convergence
    (fun η : ℂ => 2 * ((‖η‖ ^ 2 + 1) ^ 2)⁻¹ * M) (fun k => ?_) ((hj.1.const_mul 2).mul_const M)
    (fun k => Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => ?_)
  · exact (cj.smul (hc.comp (continuous_const_smul _))).aestronglyMeasurable
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · refine (Tendsto.const_smul ((hc.tendsto 0).comp ?_) _)
    have := tendsto_one_div_add_atTop_nhds_zero_nat.smul_const η
    rwa [zero_smul] at this

/-- `∂̄` identity for smooth compactly supported maps. -/
theorem int_inv_dbar {h : ℂ → Cn n} (h1 : ContDiff ℝ 1 h) (h2 : HasCompactSupport h) :
    ∫ ζ, ζ⁻¹ • (pd 1 h ζ + I • pd I h ζ) = -(((2 * Real.pi : ℝ) : ℂ) • h 0) := by
  have c : ∀ e, Continuous (pd e h) := fun e =>
    (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have s : ∀ e, HasCompactSupport (pd e h) := fun e => hasCompactSupport_pd h2 e
  have cF : Continuous (fun ζ => pd 1 h ζ + I • pd I h ζ) := (c 1).add ((c I).const_smul I)
  have sF : HasCompactSupport (fun ζ => pd 1 h ζ + I • pd I h ζ) :=
    (s 1).add ((s I).comp_left (g := fun v : Cn n => I • v) (smul_zero I))
  refine tendsto_nhds_unique (tendsto_int_mker cF sF) ?_
  have e : ∀ k : ℕ, ∫ ζ, mker (1 / ((k:ℝ) + 1)) ζ • (pd 1 h ζ + I • pd I h ζ) =
      -∫ ζ, ((2 * ((1 / ((k:ℝ) + 1)) ^ 2 /
        (‖ζ‖ ^ 2 + (1 / ((k:ℝ) + 1)) ^ 2) ^ 2) : ℝ) : ℂ) • h ζ := by
    intro k
    have hε : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    set ε := 1 / ((k:ℝ) + 1)
    have cm : Continuous (mker ε) := (differentiable_mker hε).continuous
    have i1 : Integrable (fun ζ => mker ε ζ • pd 1 h ζ) :=
      integrable_cont (cm.smul (c 1)) (s 1).smul_left
    have i2 : Integrable (fun ζ => mker ε ζ • pd I h ζ) :=
      integrable_cont (cm.smul (c I)) (s I).smul_left
    have j1 : Integrable (fun ζ => mkerD ε 1 ζ • h ζ) :=
      integrable_cont ((continuous_mkerD hε 1).smul h1.continuous) h2.smul_left
    have j2 : Integrable (fun ζ => mkerD ε I ζ • h ζ) :=
      integrable_cont ((continuous_mkerD hε I).smul h1.continuous) h2.smul_left
    have e0 : (fun ζ => mker ε ζ • (pd 1 h ζ + I • pd I h ζ)) =
        fun ζ => mker ε ζ • pd 1 h ζ + I • (mker ε ζ • pd I h ζ) := by
      funext ζ
      rw [smul_add, smul_comm]
    have i2' : Integrable (fun ζ => I • (mker ε ζ • pd I h ζ)) := i2.smul I
    have j2' : Integrable (fun ζ => I • (mkerD ε I ζ • h ζ)) := j2.smul I
    rw [e0, integral_add i1 i2', integral_smul, ibp_mker hε h1 h2, ibp_mker hε h1 h2,
      smul_neg, ← neg_add, ← integral_smul, ← integral_add j1 j2']
    congr 2
    funext ζ
    rw [smul_smul, ← add_smul, mkerD_add hε]
  simp only [e]
  exact (tendsto_int_delta h1.continuous h2).neg

/-- `∂` identity for smooth compactly supported maps. -/
theorem int_inv_d {h : ℂ → Cn n} (h1 : ContDiff ℝ 1 h) (h2 : HasCompactSupport h) :
    ∫ ζ, ζ⁻¹ • (pd 1 h ζ - I • pd I h ζ) = (2:ℂ) • ∫ ζ, sing (kker 0) h 0 1 ζ := by
  obtain ⟨C, R, ha⟩ := exists_adm_of_compact h1 h2
  have c : ∀ e, Continuous (pd e h) := fun e =>
    (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have s : ∀ e, HasCompactSupport (pd e h) := fun e => hasCompactSupport_pd h2 e
  have cF : Continuous (fun ζ => pd 1 h ζ - I • pd I h ζ) := (c 1).sub ((c I).const_smul I)
  have sF : HasCompactSupport (fun ζ => pd 1 h ζ - I • pd I h ζ) :=
    (s 1).comp₂_left ((s I).comp_left (g := fun v : Cn n => I • v) (smul_zero I))
      (m := fun x y => x - y) (sub_zero 0)
  refine tendsto_nhds_unique (tendsto_int_mker cF sF) ?_
  have e : ∀ k : ℕ, ∫ ζ, mker (1 / ((k:ℝ) + 1)) ζ • (pd 1 h ζ - I • pd I h ζ) =
      (2:ℂ) • ∫ ζ, sing (kker (1 / ((k:ℝ) + 1))) h 0 1 ζ := by
    intro k
    have hε : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    set ε := 1 / ((k:ℝ) + 1)
    have cm : Continuous (mker ε) := (differentiable_mker hε).continuous
    have i1 : Integrable (fun ζ => mker ε ζ • pd 1 h ζ) :=
      integrable_cont (cm.smul (c 1)) (s 1).smul_left
    have i2 : Integrable (fun ζ => mker ε ζ • pd I h ζ) :=
      integrable_cont (cm.smul (c I)) (s I).smul_left
    have j1 : Integrable (fun ζ => mkerD ε 1 ζ • h ζ) :=
      integrable_cont ((continuous_mkerD hε 1).smul h1.continuous) h2.smul_left
    have j2 : Integrable (fun ζ => mkerD ε I ζ • h ζ) :=
      integrable_cont ((continuous_mkerD hε I).smul h1.continuous) h2.smul_left
    have e0 : (fun ζ => mker ε ζ • (pd 1 h ζ - I • pd I h ζ)) =
        fun ζ => mker ε ζ • pd 1 h ζ - I • (mker ε ζ • pd I h ζ) := by
      funext ζ
      rw [smul_sub, smul_comm]
    have i2' : Integrable (fun ζ => I • (mker ε ζ • pd I h ζ)) := i2.smul I
    have j2' : Integrable (fun ζ => I • (mkerD ε I ζ • h ζ)) := j2.smul I
    have e4 : (fun ζ => mkerD ε 1 ζ • h ζ - I • (mkerD ε I ζ • h ζ)) =
        fun ζ => -((2:ℂ) • (kker ε ζ • h (0 + ζ))) := by
      funext ζ
      rw [smul_smul, ← sub_smul, mkerD_sub hε, zero_add, neg_smul, smul_smul]
    rw [e0, integral_sub i1 i2', integral_smul, ibp_mker hε h1 h2, ibp_mker hε h1 h2,
      smul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← integral_smul, ← integral_sub j1 j2',
      e4, integral_neg, neg_neg, integral_smul, integral_sing_reg ha hε one_pos]
  simp only [e]
  refine Tendsto.const_smul ?_ _
  have hb := (integrable_sing ha (ker_kker 0) 0 one_pos).norm
  refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) hb
    (fun k => Eventually.of_forall fun ζ => ?_) (Eventually.of_forall fun ζ => ?_)
  · exact (integrable_sing ha (ker_kker _) 0 one_pos).aestronglyMeasurable
  · simp only [sing, norm_smul]
    refine mul_le_mul_of_nonneg_right ((norm_kker_le _ _).trans_eq ?_) (norm_nonneg _)
    rw [kker_zero, norm_inv, norm_pow, inv_pow]
  · exact ((tendsto_mker ζ).pow 2).smul_const _

/-! ### Derivatives of the Cauchy transform -/

theorem hasFDerivAt_cauchy {g : ℂ → Cn n} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (z : ℂ) : ∃ L : ℂ →L[ℝ] Cn n, HasFDerivAt (cauchy g) L z ∧
      ∀ e, L e = (Real.pi : ℂ)⁻¹ • ∫ ζ, ζ⁻¹ • pd e g (z - ζ) := by
  have hd := h2.hasFDerivAt_convolution_right (𝕜 := ℝ) (L := ContinuousLinearMap.lsmul ℝ ℂ)
    (μ := volume) locallyIntegrable_inv h1 z
  have hex := (h2.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Cn n →L[ℝ] Cn n).precompR ℂ)
    locallyIntegrable_inv (h1.continuous_fderiv le_rfl) z
  refine ⟨_, hd.const_smul ((Real.pi : ℂ)⁻¹), fun e => ?_⟩
  rw [ContinuousLinearMap.smul_apply, MeasureTheory.convolution_def,
    ContinuousLinearMap.integral_apply hex]
  rfl

theorem pd_reflect {g : ℂ → Cn n} (hg : Differentiable ℝ g) (z e ζ : ℂ) :
    pd e (fun ζ => g (z - ζ)) ζ = -pd e g (z - ζ) := by
  have h3 : HasFDerivAt (fun ζ : ℂ => z - ζ) (-ContinuousLinearMap.id ℝ ℂ) ζ := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) ζ).const_sub z
  have h4 := (hg (z - ζ)).hasFDerivAt.comp ζ h3
  show fderiv ℝ (g ∘ fun ζ => z - ζ) ζ e = -fderiv ℝ g (z - ζ) e
  rw [h4.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

theorem solve_pd (X Y a b : Cn n) (c : ℂ) (eA : X + I • Y = (2 * c) • a)
    (eB : X - I • Y = (2 * c) • b) : X = c • (b + a) ∧ Y = c • (I • (b - a)) := by
  have h2 : (2:ℂ) ≠ 0 := two_ne_zero
  have hX : X = c • (b + a) := by
    refine smul_right_injective (Cn n) h2 ?_
    show (2:ℂ) • X = (2:ℂ) • (c • (b + a))
    have : (2:ℂ) • X = (X + I • Y) + (X - I • Y) := by rw [two_smul]; abel
    rw [this, eA, eB, smul_smul, smul_add, add_comm]
  have hY : I • Y = c • (a - b) := by
    refine smul_right_injective (Cn n) h2 ?_
    show (2:ℂ) • (I • Y) = (2:ℂ) • (c • (a - b))
    have : (2:ℂ) • (I • Y) = (X + I • Y) - (X - I • Y) := by rw [two_smul]; abel
    rw [this, eA, eB, smul_smul, smul_sub]
  refine ⟨hX, ?_⟩
  have : Y = (-I) • (I • Y) := by rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [this, hY, smul_smul, smul_smul, neg_mul, mul_comm c I, neg_smul, ← smul_neg, neg_sub,
    mul_comm]

theorem hasFDerivAt_cauchy_smooth {g : ℂ → Cn n} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) (z : ℂ) : HasFDerivAt (cauchy g)
      (assemble (beurling g z + g z) (I • (beurling g z - g z))) z := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_cauchy h1 h2 z
  have hgd : Differentiable ℝ g := h1.differentiable le_rfl
  set h : ℂ → Cn n := fun ζ => g (z - ζ) with hh
  have k1 : ContDiff ℝ 1 h := h1.comp (contDiff_const.sub contDiff_id)
  have k2 : HasCompactSupport h := h2.comp_homeomorph (Homeomorph.subLeft z)
  have c : ∀ e, Continuous (pd e g) := fun e =>
    (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have s : ∀ e, HasCompactSupport (pd e g) := fun e => hasCompactSupport_pd h2 e
  set X := ∫ ζ : ℂ, ζ⁻¹ • pd 1 g (z - ζ) with hX
  set Y := ∫ ζ : ℂ, ζ⁻¹ • pd I g (z - ζ) with hY
  have iX : Integrable (fun ζ : ℂ => ζ⁻¹ • pd 1 g (z - ζ)) := integrable_inv_smul (c 1) (s 1) z
  have iY : Integrable (fun ζ : ℂ => ζ⁻¹ • pd I g (z - ζ)) := integrable_inv_smul (c I) (s I) z
  have iY' : Integrable (fun ζ : ℂ => I • (ζ⁻¹ • pd I g (z - ζ))) := iY.smul I
  have eA : X + I • Y = ((2:ℂ) * (Real.pi : ℂ)) • g z := by
    have h3 := int_inv_dbar k1 k2
    have e0 : (fun ζ : ℂ => ζ⁻¹ • (pd 1 h ζ + I • pd I h ζ)) =
        fun ζ => -(ζ⁻¹ • pd 1 g (z - ζ) + I • (ζ⁻¹ • pd I g (z - ζ))) := by
      funext ζ
      rw [hh, pd_reflect hgd, pd_reflect hgd, smul_neg, ← neg_add, smul_neg, smul_add,
        smul_comm ζ⁻¹ I]
    rw [e0, integral_neg, integral_add iX iY', integral_smul] at h3
    have h4 := neg_inj.1 h3
    rw [← hX, ← hY] at h4
    rw [h4, hh, ofReal_mul, ofReal_ofNat]
    simp only [sub_zero]
  have eB : X - I • Y = ((2:ℂ) * (Real.pi : ℂ)) • beurling g z := by
    have h3 := int_inv_d k1 k2
    have e0 : (fun ζ : ℂ => ζ⁻¹ • (pd 1 h ζ - I • pd I h ζ)) =
        fun ζ => -(ζ⁻¹ • pd 1 g (z - ζ) - I • (ζ⁻¹ • pd I g (z - ζ))) := by
      funext ζ
      rw [hh, pd_reflect hgd, pd_reflect hgd, smul_neg, sub_neg_eq_add, neg_add_eq_sub, neg_sub,
        smul_sub, smul_comm ζ⁻¹ I]
    have e1 : ∫ ζ, sing (kker 0) h 0 1 ζ = ∫ ζ, sing (kker 0) g z 1 ζ := by
      rw [← integral_neg_eq_self (sing (kker 0) g z 1)]
      congr 1
      funext ζ
      have e2 : (ball (0:ℂ) 1).indicator (fun _ => g z) (-ζ) =
          (ball (0:ℂ) 1).indicator (fun _ => g z) ζ := by
        by_cases hz : ζ ∈ ball (0:ℂ) 1
        · rw [indicator_of_mem hz, indicator_of_mem]
          simpa using hz
        · rw [indicator_of_not_mem hz, indicator_of_not_mem]
          simpa using hz
      simp only [sing, hh, zero_add, sub_zero, kker_neg, e2, ← sub_eq_add_neg]
    rw [e0, integral_neg, integral_sub iX iY', integral_smul, e1] at h3
    rw [← hX, ← hY] at h3
    have h5 : (Real.pi : ℂ) • beurling g z = -∫ ζ, sing (kker 0) g z 1 ζ := by
      have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [beurling, smul_smul, mul_neg, mul_inv_cancel₀ hp, neg_smul, one_smul]
    rw [mul_smul, h5, smul_neg, ← h3, neg_neg]
  obtain ⟨sX, sY⟩ := solve_pd X Y (g z) (beurling g z) (Real.pi : ℂ) eA eB
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have l1 : L 1 = beurling g z + g z := by
    rw [hv, ← hX, sX, smul_smul, inv_mul_cancel₀ hp, one_smul]
  have l2 : L I = I • (beurling g z - g z) := by
    rw [hv, ← hY, sY, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [← l1, ← l2, ← clm_eq_assemble]
  exact hL

/-! ### Mollification -/

theorem norm_bump_integral_le (φ : ContDiffBump (0:ℂ)) {F : ℂ → Cn n} {M : ℝ}
    (hF : ∀ t, ‖t‖ < φ.rOut → ‖F t‖ ≤ M) : ‖∫ t, φ.normed volume t • F t‖ ≤ M := by
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const M)
    (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _)]
    by_cases ht : ‖t‖ < φ.rOut
    · exact mul_le_mul_of_nonneg_left (hF t ht) (φ.nonneg_normed _)
    · have : φ.normed volume t = 0 := by
        refine Function.nmem_support.1 fun h => ht ?_
        rw [φ.support_normed_eq] at h
        exact mem_ball_zero_iff.1 h
      rw [this, zero_mul, zero_mul]
  · rw [integral_mul_right, φ.integral_normed, one_mul]

def moll (φ : ContDiffBump (0:ℂ)) (w : ℂ → Cn n) (x : ℂ) : Cn n :=
  ∫ t, φ.normed volume t • w (x - t)

theorem integrable_moll (φ : ContDiffBump (0:ℂ)) (hw : Continuous w) (x : ℂ) :
    Integrable (fun t => φ.normed volume t • w (x - t)) :=
  (φ.continuous_normed.smul (hw.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right

theorem adm_moll (h : Adm β w C R) (φ : ContDiffBump (0:ℂ)) (hr : φ.rOut ≤ 1) :
    Adm β (moll φ w) C (R + 1) := by
  have hR := h.one_le
  have hw := h.continuous
  refine ⟨h.pos, h.lt_one, by linarith, ⟨h.hol.nonneg, fun z => ?_, fun x y => ?_⟩, fun z hz => ?_⟩
  · exact norm_bump_integral_le φ fun t _ => h.hol.bound _
  · rw [moll, moll, ← integral_sub (integrable_moll φ hw x) (integrable_moll φ hw y)]
    simp only [← smul_sub]
    refine norm_bump_integral_le φ fun t _ => ?_
    have := h.hol.holder (x - t) (y - t)
    rwa [sub_sub_sub_cancel_right] at this
  · refine norm_le_zero_iff.1 (norm_bump_integral_le φ fun t ht => ?_)
    have : R < ‖z - t‖ := by
      have := norm_sub_norm_le z t
      linarith
    rw [h.supp _ this, norm_zero]

theorem adm_mono_radius (h : Adm β w C R) : Adm β w C (R + 1) :=
  ⟨h.pos, h.lt_one, by linarith [h.one_le], h.hol, fun z hz => h.supp z (by linarith)⟩

theorem norm_moll_sub (h : Adm β w C R) (φ : ContDiffBump (0:ℂ)) (x : ℂ) :
    ‖moll φ w x - w x‖ ≤ C * φ.rOut ^ β := by
  have hw := h.continuous
  have e : moll φ w x - w x = ∫ t, φ.normed volume t • (w (x - t) - w x) := by
    have i2 : Integrable (fun t => φ.normed volume t • w x) :=
      (φ.integrable_normed (μ := volume)).smul_const _
    simp only [smul_sub]
    rw [integral_sub (integrable_moll φ hw x) i2, integral_smul_const, φ.integral_normed,
      one_smul]
    rfl
  rw [e]
  refine norm_bump_integral_le φ fun t ht => ?_
  refine (h.hol.holder (x - t) x).trans (mul_le_mul_of_nonneg_left ?_ h.hol.nonneg)
  rw [sub_sub_cancel_left, norm_neg]
  exact Real.rpow_le_rpow (norm_nonneg _) ht.le h.pos.le

theorem adm_moll_sub (h : Adm β w C R) (φ : ContDiffBump (0:ℂ)) (hr : φ.rOut ≤ 1) :
    Adm (β/2) (fun x => moll φ w x - w x) (2 * C * φ.rOut ^ (β/2)) (R + 1) := by
  have hR := h.one_le
  have hC := h.hol.nonneg
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hr0 : 0 < φ.rOut := φ.rOut_pos
  have hsplit : φ.rOut ^ β = φ.rOut ^ (β/2) * φ.rOut ^ (β/2) := by
    rw [← Real.rpow_add hr0, add_halves]
  have hle : φ.rOut ^ β ≤ φ.rOut ^ (β/2) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr (by linarith)
  have hp : 0 ≤ φ.rOut ^ (β/2) := Real.rpow_nonneg hr0.le _
  have hm := adm_moll h φ hr
  refine ⟨by linarith, by linarith, by linarith, ⟨by positivity, fun z => ?_, fun x y => ?_⟩,
    fun z hz => ?_⟩
  · refine (norm_moll_sub h φ z).trans ?_
    calc C * φ.rOut ^ β ≤ C * φ.rOut ^ (β/2) := mul_le_mul_of_nonneg_left hle hC
      _ ≤ 2 * C * φ.rOut ^ (β/2) := mul_le_mul_of_nonneg_right (by linarith) hp
  · have hq : 0 ≤ ‖x - y‖ ^ (β/2) := Real.rpow_nonneg (norm_nonneg _) _
    rcases le_or_lt ‖x - y‖ φ.rOut with hxy | hxy
    · have e : (moll φ w x - w x) - (moll φ w y - w y) =
          (moll φ w x - moll φ w y) - (w x - w y) := by abel
      rw [e]
      have h1 := hm.hol.holder x y
      have h2 := h.hol.holder x y
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have h3 : ‖x - y‖ ^ β = ‖x - y‖ ^ (β/2) * ‖x - y‖ ^ (β/2) := by
        rw [← Real.rpow_add' (norm_nonneg _) (by linarith), add_halves]
      have h4 : ‖x - y‖ ^ (β/2) ≤ φ.rOut ^ (β/2) :=
        Real.rpow_le_rpow (norm_nonneg _) hxy (by linarith)
      have h5 := mul_le_mul_of_nonneg_right h4 hq
      rw [h3]
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ 2 * C)
      refine le_trans (le_of_eq ?_) (h6.trans_eq ?_) <;> ring
    · refine (norm_sub_le _ _).trans ((add_le_add (norm_moll_sub h φ x)
        (norm_moll_sub h φ y)).trans ?_)
      have h4 : φ.rOut ^ (β/2) ≤ ‖x - y‖ ^ (β/2) :=
        Real.rpow_le_rpow hr0.le hxy.le (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4 hp
      rw [hsplit]
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ 2 * C)
      refine le_trans (le_of_eq ?_) (h6.trans_eq ?_) <;> ring
  · have h1 : moll φ w z = 0 := hm.supp z hz
    have h2 : w z = 0 := h.supp z (by linarith)
    rw [h1, h2, sub_zero]

theorem contDiff_moll (φ : ContDiffBump (0:ℂ)) (hw : Continuous w) :
    ContDiff ℝ 1 (moll φ w) := by
  have := (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (n := 1)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Cn n →L[ℝ] Cn n) (μ := volume)
    (φ.contDiff_normed (μ := volume)) (hw.locallyIntegrable (μ := volume))
  exact this

theorem hasCompactSupport_of_adm (h : Adm β w C R) : HasCompactSupport w := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) R) fun z hz => h.supp z ?_
  rw [mem_closedBall_zero_iff] at hz
  exact not_le.1 hz

/-- The sup bound for the Cauchy transform. -/
theorem norm_cauchy_le {f : ℂ → Cn n} {M R : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hb : ∀ z, ‖f z‖ ≤ M)
    (hs : ∀ z, R < ‖z‖ → f z = 0) (z : ℂ) : ‖cauchy f z‖ ≤ 3 * R * M := by
  rw [cauchy, norm_smul, norm_pi_inv, inv_mul_le_iff₀ Real.pi_pos]
  have h1 := near_rpow (r := R) (s := -1) hR (by norm_num)
  have i2 : Integrable ((closedBall z R).indicator fun _ => M * R⁻¹) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  set G : ℂ → ℝ := fun ζ => M * (Iio R).indicator (fun y => y ^ (-1:ℝ)) ‖ζ‖ +
    (closedBall z R).indicator (fun _ => M * R⁻¹) ζ with hG
  have hGi : Integrable G := (h1.1.const_mul M).add i2
  have hle : ∀ ζ, ‖ζ⁻¹ • f (z - ζ)‖ ≤ G ζ := by
    intro ζ
    have n1 : 0 ≤ M * (Iio R).indicator (fun y => y ^ (-1:ℝ)) ‖ζ‖ :=
      mul_nonneg hM (indicator_rpow_nonneg _ _ _ (norm_nonneg _))
    have n2 : 0 ≤ (closedBall z R).indicator (fun _ => M * R⁻¹) ζ :=
      indicator_nonneg (fun _ _ => by positivity) _
    rw [norm_smul, norm_inv]
    by_cases hζ : ‖ζ‖ < R
    · have h2 : ‖ζ‖ ∈ Iio R := hζ
      refine le_trans ?_ (le_add_of_nonneg_right n2)
      rw [indicator_of_mem h2, Real.rpow_neg_one, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.2 (norm_nonneg _))
    · refine le_trans ?_ (le_add_of_nonneg_left n1)
      by_cases h2 : f (z - ζ) = 0
      · rw [h2, norm_zero, mul_zero]; exact n2
      have h3 : ‖z - ζ‖ ≤ R := not_lt.1 fun h4 => h2 (hs _ h4)
      have h4 : ζ ∈ closedBall z R := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h3
      rw [indicator_of_mem h4, mul_comm M]
      exact mul_le_mul (inv_anti₀ hR (not_lt.1 hζ)) (hb _) (norm_nonneg _)
        (inv_nonneg.2 hR.le)
  refine (norm_integral_le_of_norm_le hGi (Eventually.of_forall hle)).trans_eq ?_
  rw [hG, integral_add (h1.1.const_mul M) i2, integral_mul_left, h1.2,
    integral_indicator_const _ measurableSet_closedBall, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal,
    NNReal.coe_real_pi, smul_eq_mul, show (-1:ℝ) + 2 = 1 by norm_num, Real.rpow_one]
  field_simp
  ring

theorem cauchy_sub {f g : ℂ → Cn n} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) (z : ℂ) :
    cauchy (fun x => f x - g x) z = cauchy f z - cauchy g z := by
  unfold cauchy
  simp only [smul_sub (M := ℂ) (A := Cn n)]
  rw [integral_sub (integrable_inv_smul hf hfs z) (integrable_inv_smul hg hgs z), smul_sub]

theorem assemble_sub (a b a' b' : Cn n) :
    assemble a b - assemble a' b' = assemble (a - a') (b - b') := by
  refine ContinuousLinearMap.ext fun h => ?_
  rw [ContinuousLinearMap.sub_apply, assemble_apply, assemble_apply, assemble_apply, smul_sub,
    smul_sub]
  abel

theorem hasFDerivAt_cauchy_adm (h : Adm β w C R) (z : ℂ) : HasFDerivAt (cauchy w)
    (assemble (beurling w z + w z) (I • (beurling w z - w z))) z := by
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hR := h.one_le
  have hC := h.hol.nonneg
  have hwc := h.continuous
  have hws := hasCompactSupport_of_adm h
  set r : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 2) with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k ≤ 1 := fun k => by
    rw [hr]
    refine (div_le_one (by positivity)).2 ?_
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hrt : Tendsto r atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, hr, Nat.cast_add, Nat.cast_one]
    ring_nf
  let φ : ℕ → ContDiffBump (0:ℂ) := fun k =>
    ⟨r k / 2, r k, half_pos (hr0 k), half_lt_self (hr0 k)⟩
  set m : ℕ → ℂ → Cn n := fun k => moll (φ k) w with hm
  have hφ : ∀ k, (φ k).rOut = r k := fun k => rfl
  have am : ∀ k, Adm β (m k) C (R + 1) := fun k => adm_moll h (φ k) (hr1 k)
  have ad : ∀ k, Adm (β/2) (fun x => m k x - w x) (2 * C * r k ^ (β/2)) (R + 1) :=
    fun k => adm_moll_sub h (φ k) (hr1 k)
  have mc : ∀ k, ContDiff ℝ 1 (m k) := fun k => contDiff_moll (φ k) hwc
  have ms : ∀ k, HasCompactSupport (m k) := fun k => hasCompactSupport_of_adm (am k)
  have md : ∀ k x, ‖m k x - w x‖ ≤ C * r k ^ β := fun k x => norm_moll_sub h (φ k) x
  have hS : ∀ k x, ‖beurling (m k) x - beurling w x‖ ≤
      supConst (β/2) (R + 1) * (2 * C * r k ^ (β/2)) := by
    intro k x
    rw [← beurling_sub (am k) (adm_mono_radius h)]
    exact beurling_sup (ad k) x
  set B : ℕ → ℝ := fun k => 2 * (supConst (β/2) (R + 1) * (2 * C * r k ^ (β/2)) + C * r k ^ β)
    with hB
  have hpow : ∀ s : ℝ, 0 < s → Tendsto (fun k => r k ^ s) atTop (𝓝 0) := by
    intro s hs
    have := hrt.rpow_const (p := s) (Or.inr hs.le)
    rwa [Real.zero_rpow hs.ne'] at this
  have hBt : Tendsto B atTop (𝓝 0) := by
    have h1 := ((hpow (β/2) (by linarith)).const_mul (2 * C)).const_mul (supConst (β/2) (R + 1))
    have h2 := (hpow β hβ).const_mul C
    have h3 := (h1.add h2).const_mul 2
    simpa only [mul_zero, add_zero] using h3
  refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun k => cauchy (m k))
    (f' := fun k x => assemble (beurling (m k) x + m k x) (I • (beurling (m k) x - m k x)))
    (g' := fun x => assemble (beurling w x + w x) (I • (beurling w x - w x))) ?_
    (fun k x => hasFDerivAt_cauchy_smooth (mc k) (ms k) x) (fun x => ?_) z
  · refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
    refine (hBt.eventually (gt_mem_nhds hδ)).mono fun k hk x => ?_
    refine lt_of_le_of_lt ?_ hk
    rw [dist_comm, dist_eq_norm, assemble_sub]
    refine (norm_assemble_le _ _).trans ?_
    set ds := beurling (m k) x - beurling w x with hds
    set dm := m k x - w x with hdm
    have e1 : beurling (m k) x + m k x - (beurling w x + w x) = ds + dm := by
      rw [hds, hdm]; abel
    have e2 : I • (beurling (m k) x - m k x) - I • (beurling w x - w x) = I • (ds - dm) := by
      rw [← smul_sub, hds, hdm]; congr 1; abel
    have hI : ‖I • (ds - dm)‖ = ‖ds - dm‖ := by
      rw [norm_smul, Complex.norm_eq_abs, Complex.abs_I, one_mul]
    rw [e1, e2, hI]
    refine (add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_
    have h1 : ‖ds‖ ≤ supConst (β/2) (R + 1) * (2 * C * r k ^ (β/2)) := hS k x
    have h2 : ‖dm‖ ≤ C * r k ^ β := md k x
    simp only [hB]
    linarith
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hb : ∀ k, ‖cauchy (m k) x - cauchy w x‖ ≤ 3 * (R + 1) * (C * r k ^ β) := by
      intro k
      rw [← cauchy_sub (mc k).continuous (ms k) hwc hws]
      refine norm_cauchy_le (by linarith) (mul_nonneg hC (Real.rpow_nonneg (hr0 k).le _))
        (md k) (fun y hy => ?_) x
      exact (ad k).supp y hy
    refine squeeze_zero (fun k => norm_nonneg _) hb ?_
    have := ((hpow β hβ).const_mul C).const_mul (3 * (R + 1))
    simpa only [mul_zero] using this

theorem continuous_assemble {a b : ℂ → Cn n} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => assemble (a x) (b x)) :=
  (((ContinuousLinearMap.smulRightL ℝ ℂ (Cn n)) reCLM).continuous.comp ha).add
    (((ContinuousLinearMap.smulRightL ℝ ℂ (Cn n)) imCLM).continuous.comp hb)

theorem contDiff_cauchy (h : Adm β w C R) : ContDiff ℝ 1 (cauchy w) := by
  have hD := hasFDerivAt_cauchy_adm h
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hD x).differentiableAt, ?_⟩
  have e : fderiv ℝ (cauchy w) =
      fun x => assemble (beurling w x + w x) (I • (beurling w x - w x)) :=
    funext fun x => (hD x).fderiv
  rw [e]
  have hS : Continuous (beurling w) := (holBd_beurling h).continuous h.pos
  exact continuous_assemble (hS.add h.continuous) ((hS.sub h.continuous).const_smul I)

theorem pd_cauchy_one (h : Adm β w C R) (z : ℂ) : pd 1 (cauchy w) z = beurling w z + w z := by
  unfold pd
  rw [(hasFDerivAt_cauchy_adm h z).fderiv, assemble_apply, one_re, one_im, one_smul, zero_smul,
    add_zero]

theorem pd_cauchy_I (h : Adm β w C R) (z : ℂ) :
    pd I (cauchy w) z = I • (beurling w z - w z) := by
  unfold pd
  rw [(hasFDerivAt_cauchy_adm h z).fderiv, assemble_apply, I_re, I_im, one_smul, zero_smul,
    zero_add]

theorem cauchy_decay (h : Adm β w C R) (z : ℂ) (hz : 2 * R ≤ ‖z‖) :
    ‖cauchy w z‖ ≤ 2 * C * R ^ 2 / ‖z‖ := by
  have hC := h.hol.nonneg
  have hR := h.one_le
  have hz0 : 0 < ‖z‖ := by linarith
  rw [cauchy, norm_smul, norm_pi_inv, inv_mul_le_iff₀ Real.pi_pos]
  have hb : ∀ ζ, ‖ζ⁻¹ • w (z - ζ)‖ ≤
      (closedBall z R).indicator (fun _ => 2 * C / ‖z‖) ζ := by
    intro ζ
    by_cases h2 : w (z - ζ) = 0
    · rw [h2, smul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    have h3 : ‖z - ζ‖ ≤ R := not_lt.1 fun h4 => h2 (h.supp _ h4)
    have h4 : ζ ∈ closedBall z R := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h3
    have h5 : ‖z‖ / 2 ≤ ‖ζ‖ := by
      have := norm_sub_norm_le z ζ
      linarith
    rw [indicator_of_mem h4, norm_smul, norm_inv]
    refine (mul_le_mul (inv_anti₀ (by positivity) h5) (h.hol.bound _) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp
  refine (norm_integral_le_of_disc (by linarith) (by positivity) hb).trans_eq ?_
  ring

/-! ### The `L²` identity -/

/-- The antisymmetric form `re ⟪x, i y⟫`. -/
def qf (x y : Cn n) : ℝ := (inner (𝕜 := ℂ) x (I • y)).re

theorem qf_eq (x y : Cn n) : qf x y = -(inner (𝕜 := ℂ) x y).im := by
  rw [qf, inner_smul_right, I_mul_re]

theorem qf_anti (x y : Cn n) : qf x y = -qf y x := by
  rw [qf_eq, qf_eq, ← inner_conj_symm (𝕜 := ℂ) x y, conj_im]

theorem qf_self (x : Cn n) : qf x x = 0 := by
  have := qf_anti x x
  linarith

theorem qf_sub_left (x x' y : Cn n) : qf (x - x') y = qf x y - qf x' y := by
  rw [qf, qf, qf, inner_sub_left, sub_re]

theorem qf_sub_right (x y y' : Cn n) : qf x (y - y') = qf x y - qf x y' := by
  rw [qf, qf, qf, smul_sub (M := ℂ) (A := Cn n), inner_sub_right, sub_re]

theorem qf_smul (c : ℝ) (x y : Cn n) : qf (c • x) (c • y) = c ^ 2 * qf x y := by
  rw [qf_eq, qf_eq, ← Complex.coe_smul c x, ← Complex.coe_smul c y, inner_smul_left,
    inner_smul_right, conj_ofReal, ← mul_assoc, ← ofReal_mul, im_ofReal_mul]
  ring

theorem abs_qf_le (x y : Cn n) : |qf x y| ≤ ‖x‖ * ‖y‖ := by
  refine (abs_re_le_abs _).trans ?_
  rw [← Complex.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_smul, Complex.norm_eq_abs I, Complex.abs_I, one_mul]

theorem continuous_qf {X : Type*} [TopologicalSpace X] {u v : X → Cn n} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => qf (u z) (v z)) :=
  continuous_re.comp (hu.inner (hv.const_smul I))

theorem integrable_qf {u v : ℂ → Cn n} (hu : Continuous u) (hv : Continuous v)
    (hs : HasCompactSupport u) : Integrable (fun z => qf (u z) (v z)) := by
  refine (continuous_qf hu hv).integrable_of_hasCompactSupport (hs.mono fun z hz => ?_)
  refine Function.mem_support.2 fun h => hz ?_
  show qf (u z) (v z) = 0
  rw [qf, h, inner_zero_left, zero_re]

def qfT (d : ℂ → Cn n) (a : ℂ) : ℝ := ∫ z, qf (d z) (d (z + a))

theorem qfT_shift (d : ℂ → Cn n) (a b : ℂ) :
    ∫ z, qf (d (z + a)) (d (z + b)) = qfT d (b - a) := by
  refine Eq.trans ?_
    (integral_add_right_eq_self (μ := volume) (fun z => qf (d z) (d (z + (b - a)))) a)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show qf (d (z + a)) (d (z + b)) = qf (d (z + a)) (d (z + a + (b - a)))
  rw [show z + a + (b - a) = z + b by ring]

theorem qfT_neg (d : ℂ → Cn n) (a : ℂ) : qfT d (-a) = -qfT d a := by
  have h1 := qfT_shift d a 0
  have h2 : (0:ℂ) - a = -a := zero_sub a
  rw [h2] at h1
  rw [← h1, qfT, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show qf (d (z + a)) (d (z + 0)) = -qf (d z) (d (z + a))
  rw [add_zero, qf_anti]

theorem qfT_diff {d : ℂ → Cn n} (hdc : Continuous d) (h2 : HasCompactSupport d) (a b : ℂ) :
    ∫ z, qf (d (z + a) - d z) (d (z + b) - d z) = qfT d (b - a) + qfT d a - qfT d b := by
  have hsh : ∀ a : ℂ, Continuous (fun z => d (z + a)) := fun a =>
    hdc.comp (continuous_id.add continuous_const)
  have hss : ∀ a : ℂ, HasCompactSupport (fun z => d (z + a)) := fun a =>
    h2.comp_homeomorph (Homeomorph.addRight a)
  have i1 : Integrable (fun z => qf (d (z + a)) (d (z + b))) :=
    integrable_qf (hsh a) (hsh b) (hss a)
  have i2 : Integrable (fun z => qf (d (z + a)) (d z)) := integrable_qf (hsh a) hdc (hss a)
  have i3 : Integrable (fun z => qf (d z) (d (z + b))) := integrable_qf hdc (hsh b) h2
  have i4 : Integrable (fun z => qf (d z) (d z)) := integrable_qf hdc hdc h2
  have e : (fun z => qf (d (z + a) - d z) (d (z + b) - d z)) = fun z =>
      (qf (d (z + a)) (d (z + b)) - qf (d (z + a)) (d z)) -
        (qf (d z) (d (z + b)) - qf (d z) (d z)) := by
    funext z
    rw [qf_sub_left, qf_sub_right, qf_sub_right]
  have i12 : Integrable (fun z => qf (d (z + a)) (d (z + b)) - qf (d (z + a)) (d z)) :=
    i1.sub i2
  have i34 : Integrable (fun z => qf (d z) (d (z + b)) - qf (d z) (d z)) := i3.sub i4
  have e5 : ∫ z, qf (d (z + a)) (d z) = -qfT d a := by
    have h3 := qfT_shift d a 0
    have h4 : (0:ℂ) - a = -a := zero_sub a
    rw [h4, qfT_neg] at h3
    simp only [add_zero] at h3
    exact h3
  have e6 : ∫ z, qf (d z) (d z) = 0 := by simp only [qf_self, integral_zero]
  have e7 : ∫ z, qf (d z) (d (z + b)) = qfT d b := rfl
  rw [e, integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, qfT_shift, e5, e6, e7]
  ring

theorem integral_qf_diff_neg {d : ℂ → Cn n} (hdc : Continuous d) (h2 : HasCompactSupport d)
    (a b : ℂ) : ∫ z, qf (d (z + -a) - d z) (d (z + -b) - d z) =
      -∫ z, qf (d (z + a) - d z) (d (z + b) - d z) := by
  rw [qfT_diff hdc h2, qfT_diff hdc h2, show -b - -a = -(b - a) by ring, qfT_neg, qfT_neg,
    qfT_neg]
  ring

/-- The difference quotient of `d` in direction `e`. -/
def quot (d : ℂ → Cn n) (t : ℝ) (e z : ℂ) : Cn n := t⁻¹ • (d (z + t • e) - d z)

theorem integral_quot_eq (d : ℂ → Cn n) (t : ℝ) :
    ∫ z, qf (quot d t 1 z) (quot d t I z) =
      (t⁻¹) ^ 2 * ∫ z, qf (d (z + t • (1:ℂ)) - d z) (d (z + t • I) - d z) := by
  rw [← integral_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show qf (quot d t 1 z) (quot d t I z) = _
  rw [quot, quot, qf_smul]

theorem integral_quot_neg {d : ℂ → Cn n} (hdc : Continuous d) (h2 : HasCompactSupport d)
    (t : ℝ) : ∫ z, qf (quot d (-t) 1 z) (quot d (-t) I z) =
      -∫ z, qf (quot d t 1 z) (quot d t I z) := by
  rw [integral_quot_eq, integral_quot_eq, neg_smul, neg_smul, integral_qf_diff_neg hdc h2,
    inv_neg, neg_sq, mul_neg]

theorem tendsto_quot {d : ℂ → Cn n} (h1 : ContDiff ℝ 1 d) (e z : ℂ) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] 0)) :
    Tendsto (fun k => quot d (t k) e z) atTop (𝓝 (pd e d z)) := by
  have h3 : HasDerivAt (fun s : ℝ => d (z + s • e)) (pd e d z) 0 := by
    have h4 : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
    have h5 : HasFDerivAt d (fderiv ℝ d z) (z + (0:ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (h1.differentiable le_rfl z).hasFDerivAt
    exact h5.comp_hasDerivAt (0:ℝ) h4
  have h6 := hasDerivAt_iff_tendsto_slope_zero.1 h3
  refine (h6.comp ht).congr fun k => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, quot]

theorem norm_quot_le {d : ℂ → Cn n} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, ‖d x - d y‖ ≤ L * ‖x - y‖) (t : ℝ) (e z : ℂ) (he : ‖e‖ = 1) :
    ‖quot d t e z‖ ≤ L := by
  rw [quot, norm_smul, norm_inv]
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0, norm_zero, inv_zero, zero_mul]; exact hL
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 h0)]
  refine (hl _ _).trans_eq ?_
  rw [add_sub_cancel_left, norm_smul, he, mul_one, mul_comm]

theorem quot_eq_zero {d : ℂ → Cn n} {R0 : ℝ} (hd0 : ∀ z, R0 < ‖z‖ → d z = 0) (t : ℝ)
    (ht : |t| ≤ 1) (z : ℂ) (hz : R0 + 1 < ‖z‖) : quot d t 1 z = 0 := by
  have h3 : d z = 0 := hd0 z (by linarith)
  have h4 : d (z + t • (1:ℂ)) = 0 := by
    refine hd0 _ ?_
    have h5 := norm_sub_le (z + t • (1:ℂ)) (t • (1:ℂ))
    rw [add_sub_cancel_right, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at h5
    linarith
  rw [quot, h3, h4, sub_zero, smul_zero]

theorem tendsto_int_quot {d : ℂ → Cn n} (h1 : ContDiff ℝ 1 d) (h2 : HasCompactSupport d)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] 0)) (ht1 : ∀ k, |t k| ≤ 1) :
    Tendsto (fun k => ∫ z, qf (quot d (t k) 1 z) (quot d (t k) I z)) atTop
      (𝓝 (∫ z, qf (pd 1 d z) (pd I d z))) := by
  have hdc := h1.continuous
  obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact h1 h2
  obtain ⟨R0, hR0⟩ := h2.isCompact.isBounded.subset_closedBall (0:ℂ)
  have hd0 : ∀ z, R0 < ‖z‖ → d z = 0 := fun z hz =>
    image_eq_zero_of_nmem_tsupport fun h3 => not_le.2 hz (mem_closedBall_zero_iff.1 (hR0 h3))
  have hbi : Integrable ((closedBall (0:ℂ) (R0 + 1)).indicator fun _ => L * L) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  have hI : ‖(I:ℂ)‖ = 1 := by rw [Complex.norm_eq_abs, Complex.abs_I]
  have cq : ∀ (s : ℝ) (e : ℂ), Continuous (quot d s e) := fun s e =>
    ((hdc.comp (continuous_id.add continuous_const)).sub hdc).const_smul _
  refine tendsto_integral_of_dominated_convergence _
    (fun k => (continuous_qf (cq (t k) 1) (cq (t k) I)).aestronglyMeasurable) hbi
    (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs]
    by_cases hz : z ∈ closedBall (0:ℂ) (R0 + 1)
    · rw [indicator_of_mem hz]
      exact (abs_qf_le _ _).trans (mul_le_mul (norm_quot_le hL hl _ 1 z norm_one)
        (norm_quot_le hL hl _ I z hI) (norm_nonneg _) hL)
    · rw [indicator_of_not_mem hz]
      have h3 : R0 + 1 < ‖z‖ := by
        rw [mem_closedBall_zero_iff] at hz
        exact not_le.1 hz
      rw [quot_eq_zero hd0 (t k) (ht1 k) z h3, qf, inner_zero_left, zero_re, abs_zero]
  · show Tendsto (fun k => (inner (𝕜 := ℂ) (quot d (t k) 1 z) (I • quot d (t k) I z)).re) atTop
      (𝓝 (inner (𝕜 := ℂ) (pd 1 d z) (I • pd I d z)).re)
    exact (continuous_re.tendsto _).comp
      ((tendsto_quot h1 1 z ht).inner ((tendsto_quot h1 I z ht).const_smul I))

theorem integral_qf_eq_zero {d : ℂ → Cn n} (h1 : ContDiff ℝ 1 d) (h2 : HasCompactSupport d) :
    ∫ z, qf (pd 1 d z) (pd I d z) = 0 := by
  have htk : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  have ht0 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht1 : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun k => (htk k).ne'⟩
  have ht2 : Tendsto (fun k : ℕ => -(1 / ((k:ℝ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := ht0.neg
      rwa [neg_zero] at this
    · exact neg_ne_zero.2 (htk k).ne'
  have hle1 : ∀ k : ℕ, |1 / ((k:ℝ) + 1)| ≤ 1 := fun k => by
    rw [abs_of_pos (htk k)]
    refine (div_le_one (by positivity)).2 ?_
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have lim1 := tendsto_int_quot h1 h2 _ ht1 hle1
  have lim2 := tendsto_int_quot h1 h2 _ ht2 (fun k => by rw [abs_neg]; exact hle1 k)
  simp only [integral_quot_neg h1.continuous h2] at lim2
  have := tendsto_nhds_unique lim1.neg lim2
  linarith

theorem l2_identity (d : ℂ → Cn n) (h1 : ContDiff ℝ 1 d) (h2 : HasCompactSupport d) :
    ∫ z : ℂ, ‖pd 1 d z + I • pd I d z‖ ^ 2 = ∫ z : ℂ, ‖pd 1 d z - I • pd I d z‖ ^ 2 := by
  have c : ∀ e, Continuous (pd e d) := fun e =>
    (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have s : ∀ e, HasCompactSupport (pd e d) := fun e => hasCompactSupport_pd h2 e
  have e : ∀ z, ‖pd 1 d z + I • pd I d z‖ ^ 2 =
      ‖pd 1 d z - I • pd I d z‖ ^ 2 + 4 * qf (pd 1 d z) (pd I d z) := by
    intro z
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), qf]
    simp only [RCLike.re_to_complex]
    ring
  have i1 : Integrable (fun z => ‖pd 1 d z - I • pd I d z‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport
      (((c 1).sub ((c I).const_smul I)).norm.pow 2) ?_
    have : HasCompactSupport (fun z => pd 1 d z - I • pd I d z) :=
      (s 1).comp₂_left ((s I).comp_left (g := fun v : Cn n => I • v) (smul_zero I))
        (m := fun x y => x - y) (sub_zero 0)
    exact this.comp_left (g := fun v : Cn n => ‖v‖ ^ 2) (by simp)
  have i2 : Integrable (fun z => 4 * qf (pd 1 d z) (pd I d z)) :=
    (integrable_qf (c 1) (c I) (s 1)).const_mul 4
  simp only [e]
  rw [integral_add i1 i2, integral_mul_left, integral_qf_eq_zero h1 h2, mul_zero, add_zero]

/-! ### Assembly -/

theorem exists_S_bound (β R : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : ℂ → Cn n) (C : ℝ), Adm β w C R → HolBd β (beurling w) (K * C) := by
  refine ⟨holConst β R, ?_, fun w C h => holBd_beurling h⟩
  have h0 : Adm β (fun _ : ℂ => (0 : Cn n)) 1 R :=
    ⟨hβ, hβ1, hR, ⟨zero_le_one, fun _ => by rw [norm_zero]; exact zero_le_one,
      fun _ _ => by
        rw [sub_self, norm_zero, one_mul]; exact Real.rpow_nonneg (norm_nonneg _) _⟩,
      fun _ _ => rfl⟩
  have := (holBd_beurling h0).nonneg
  linarith

/-- The Cauchy and Beurling transforms satisfy the properties used by the bootstrap. -/
def cauchyOps (n : ℕ) : CauchyOps n where
  T := cauchy
  S := beurling
  contDiff h := contDiff_cauchy h
  pd_one h z := pd_cauchy_one h z
  pd_I h z := pd_cauchy_I h z
  S_bound β R hβ hβ1 hR := exists_S_bound β R hβ hβ1 hR
  S_sub h1 h2 z := beurling_sub h1 h2 z
  S_smul _ c z := beurling_smul c z
  S_shift _ h z := beurling_shift h z
  decay {w β C R} h := by
    refine ⟨4 * C * R ^ 2, fun z hz => ⟨?_, beurling_decay h z hz⟩⟩
    have hC := h.hol.nonneg
    have hz0 : 0 < ‖z‖ := by linarith [h.one_le]
    refine (cauchy_decay h z hz).trans (div_le_div_of_nonneg_right ?_ hz0.le)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
  l2 d h1 h2 := l2_identity d h1 h2

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
