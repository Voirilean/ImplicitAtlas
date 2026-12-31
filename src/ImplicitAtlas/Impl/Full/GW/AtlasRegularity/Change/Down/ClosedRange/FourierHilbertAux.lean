import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RieszOp

/-!
Auxiliary 1D Fourier multiplier definitions and inverse Fourier transforms for `hilbertMult`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Fourier multiplier `-i sgn(τ) exp(-2π ε |τ|)` of the Poisson-regularized Hilbert transform. -/
def hilbertMult (ε τ : ℝ) : ℂ :=
  -Complex.I * (if 0 < τ then (1 : ℂ) else if τ < 0 then (-1 : ℂ) else 0) *
    Complex.exp ((-(2 * Real.pi * ε * |τ|) : ℝ) : ℂ)

lemma exp_neg_le_poisson {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    Real.exp (-(a * |τ|)) ≤ (2 * Real.pi / a) * poissonKernel a⁻¹ τ := by
  have hexp : Real.exp (-(a * |τ|)) ≤ 2 / (1 + (a * τ) ^ 2) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (a * τ) ^ 2),
      inv_mul_le_iff₀ (Real.exp_pos _)]
    have hsq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ a * |τ|)
    have habs : (a * |τ|) ^ 2 = (a * τ) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    nlinarith [habs, hsq, Real.exp_pos (a * |τ|), mul_nonneg ha.le (abs_nonneg τ)]
  have hpk : (2 * Real.pi / a) * poissonKernel a⁻¹ τ = 2 / (1 + (a * τ) ^ 2) := by
    unfold poissonKernel
    have hd1 : τ ^ 2 + (a⁻¹) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + (a * τ) ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', Real.pi_pos.ne', hd1, hd2]; ring
  rwa [hpk]

lemma hilbertMult_norm_le {ε : ℝ} (hε : 0 < ε) (τ : ℝ) : ‖hilbertMult ε τ‖ ≤ 1 := by
  unfold hilbertMult
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖(if 0 < τ then (1 : ℂ) else if τ < 0 then (-1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have h2 : Real.exp (-(2 * Real.pi * ε * |τ|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_le_one₀ h1 (Real.exp_pos _).le h2

lemma measurable_hilbertMult (ε : ℝ) : Measurable (hilbertMult ε) := by
  unfold hilbertMult
  refine (measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const))).mul ?_
  exact Complex.continuous_exp.measurable.comp
    (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul measurable_abs).neg))

lemma integrable_hilbertMult {ε : ℝ} (hε : 0 < ε) : Integrable (hilbertMult ε) volume := by
  let a : ℝ := 2 * Real.pi * ε
  have ha : 0 < a := by positivity
  refine ((integrable_poissonKernel (inv_pos.mpr ha)).const_mul (2 * Real.pi / a)).mono'
    (measurable_hilbertMult ε).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  unfold hilbertMult
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖(if 0 < τ then (1 : ℂ) else if τ < 0 then (-1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (exp_neg_le_poisson ha τ)

/-- Elementary complex exponential integral `∫_{0}^{∞} exp(c τ) dτ = -c⁻¹` for `Re(c) < 0`. -/
lemma integral_exp_mul_Ioi_of_re_neg {c : ℂ} (hc : c.re < 0) :
    ∫ τ in Ioi (0 : ℝ), Complex.exp (c * (τ : ℂ)) = -c⁻¹ := by
  have hc_ne : c ≠ 0 := fun h => by simp [h] at hc
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (Complex.exp (c * (τ : ℂ))) τ := fun τ _ => by
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul c
    have h2 := ((Complex.hasDerivAt_exp (c * (τ : ℂ))).comp τ h1).const_mul c⁻¹
    have hmul : c⁻¹ * (Complex.exp (c * (τ : ℂ)) * c) = Complex.exp (c * (τ : ℂ)) := by
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rwa [hmul] at h2
  have hint : IntegrableOn (fun τ : ℝ => Complex.exp (c * (τ : ℂ))) (Ioi 0) volume := by
    let a : ℝ := -c.re
    have ha : 0 < a := neg_pos.mpr hc
    refine ((integrable_poissonKernel (inv_pos.mpr ha)).const_mul (2 * Real.pi / a)).integrableOn.mono'
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun τ hτ => ?_))
    rw [Complex.norm_eq_abs, Complex.abs_exp, show (c * (τ : ℂ)).re = -(a * |τ|) by
      rw [abs_of_pos (Set.mem_Ioi.mp hτ)]; simp [a]]
    exact exp_neg_le_poisson ha τ
  have htend : Tendsto (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hEq : (fun x : ℝ => ‖c⁻¹ * Complex.exp (c * (x : ℂ))‖) =
        fun x : ℝ => ‖c⁻¹‖ * Real.exp (c.re * x) := by
      ext x; rw [norm_mul, Complex.norm_eq_abs (Complex.exp _), Complex.abs_exp]; simp
    rw [hEq]
    have hneg : Tendsto (fun x : ℝ => c.re * x) atTop atBot := by
      have hpos : Tendsto (fun x : ℝ => (-c.re) * x) atTop atTop :=
        tendsto_id.const_mul_atTop (neg_pos.mpr hc)
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Inverse Fourier transform of `hilbertMult ε` equals `t / (π (t² + ε²))`. -/
lemma fourierIntegralInv_hilbertMult {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ τ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ =
      ((Real.pi⁻¹ * (t / (t ^ 2 + ε ^ 2)) : ℝ) : ℂ) := by
  have hint : Integrable (fun τ : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ) volume :=
    (integrable_hilbertMult hε).norm.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).aestronglyMeasurable).mul
        (measurable_hilbertMult ε).aestronglyMeasurable)
      (ae_of_all _ fun τ => by
        rw [norm_mul]
        have hEq : (2 * Real.pi * Complex.I * (t * τ : ℝ) : ℂ) =
            ((2 * Real.pi * (t * τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hEq, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← MeasureTheory.integral_add_compl measurableSet_Iic hint, Set.compl_Iic]
  let c₁ : ℂ := ((-(2 * Real.pi * ε) : ℝ) : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  let c₂ : ℂ := ((-(2 * Real.pi * ε) : ℝ) : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hc₁_re : c₁.re < 0 := by simp [c₁]; positivity
  have hc₂_re : c₂.re < 0 := by simp [c₂]; positivity
  have hIoi : ∫ τ in Ioi (0 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ = Complex.I / c₁ := by
    have hEq : Set.EqOn (fun τ : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ)
        (fun τ : ℝ => (-Complex.I) * Complex.exp (c₁ * (τ : ℂ))) (Ioi 0) := fun τ hτ => by
      have hτ' : 0 < τ := hτ
      simp only [hilbertMult, hτ', ↓reduceIte, mul_one]
      calc Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) *
            (-Complex.I * Complex.exp ((-(2 * Real.pi * ε * |τ|) : ℝ) : ℂ))
          = (-Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) *
            Complex.exp ((-(2 * Real.pi * ε * |τ|) : ℝ) : ℂ)) := by ring
        _ = (-Complex.I) * Complex.exp (c₁ * (τ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; simp only [c₁]; rw [abs_of_pos hτ']; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_mul_left,
      integral_exp_mul_Ioi_of_re_neg hc₁_re]; simp [div_eq_mul_inv]
  have hIic : ∫ τ in Iic (0 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ = -Complex.I / c₂ := by
    have hsub : ∫ τ in Iic (0 : ℝ),
        Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ =
        ∫ s in Ioi (0 : ℝ), Complex.I * Complex.exp (c₂ * (s : ℂ)) := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ)
        (fun τ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t * τ : ℝ)) * hilbertMult ε τ)
      rw [neg_zero] at hneg; rw [← hneg]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs' : 0 < s := hs; have hns : -s < 0 := neg_lt_zero.mpr hs'
      simp only [hilbertMult, not_lt.mpr hns.le, hns, ↓reduceIte]
      calc Complex.exp (2 * Real.pi * Complex.I * (t * -s : ℝ)) *
            (-Complex.I * -1 * Complex.exp ((-(2 * Real.pi * ε * |-s|) : ℝ) : ℂ))
          = Complex.I * (Complex.exp (2 * Real.pi * Complex.I * (t * -s : ℝ)) *
            Complex.exp ((-(2 * Real.pi * ε * |-s|) : ℝ) : ℂ)) := by ring
        _ = Complex.I * Complex.exp (c₂ * (s : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; simp only [c₂]; rw [abs_neg, abs_of_pos hs']; push_cast; ring
    rw [hsub, integral_mul_left, integral_exp_mul_Ioi_of_re_neg hc₂_re]; simp [div_eq_mul_inv]
  rw [hIic, hIoi]
  have hc₁_ne : c₁ ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hc₂_ne : c₂ ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  rw [show -Complex.I / c₂ + Complex.I / c₁ = Complex.I * (c₂ - c₁) / (c₁ * c₂) by
    field_simp [hc₁_ne, hc₂_ne]; ring]
  have hnum : Complex.I * (c₂ - c₁) = ((4 * Real.pi * t : ℝ) : ℂ) := by
    simp only [c₁, c₂]; push_cast
    calc Complex.I * (-(2 * ↑Real.pi * ↑ε) - 2 * ↑Real.pi * ↑t * Complex.I -
          (-(2 * ↑Real.pi * ↑ε) + 2 * ↑Real.pi * ↑t * Complex.I))
        = -(4 * ↑Real.pi * ↑t) * Complex.I ^ 2 := by ring
      _ = 4 * ↑Real.pi * ↑t := by rw [Complex.I_sq]; ring
  have hden : c₁ * c₂ = ((4 * Real.pi ^ 2 * (t ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    simp only [c₁, c₂]; push_cast
    calc (-(2 * ↑Real.pi * ↑ε) + 2 * ↑Real.pi * ↑t * Complex.I) *
          (-(2 * ↑Real.pi * ↑ε) - 2 * ↑Real.pi * ↑t * Complex.I)
        = 4 * ↑Real.pi ^ 2 * ↑ε ^ 2 - 4 * ↑Real.pi ^ 2 * ↑t ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * ↑Real.pi ^ 2 * (↑t ^ 2 + ↑ε ^ 2) := by rw [Complex.I_sq]; ring
  rw [hnum, hden, ← Complex.ofReal_div]; congr 1
  have hte : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hte]; ring

/-- The difference `hilbertMult ε - hilbertMult R` is continuous on all of `ℝ` (including at `0`). -/
lemma continuous_hilbertMult_sub {ε R : ℝ} :
    Continuous (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ) := by
  let diff : ℝ → ℂ := fun τ =>
    Complex.exp ((-(2 * Real.pi * ε * |τ|) : ℝ) : ℂ) -
    Complex.exp ((-(2 * Real.pi * R * |τ|) : ℝ) : ℂ)
  have hdiff_cont : Continuous diff :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_abs).neg))).sub
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_abs).neg)))
  have hEq : (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ) =
      fun τ : ℝ => -Complex.I * ((if 0 ≤ τ then (1 : ℂ) else (-1 : ℂ)) * diff τ) := by
    ext τ; unfold hilbertMult diff
    rcases lt_trichotomy τ 0 with h | rfl | h
    · simp [h, not_lt.mpr h.le, not_le.mpr h]; ring
    · simp
    · simp [h, h.le]; ring
  rw [hEq]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun τ₀ => ?_)
  by_cases h0 : τ₀ = 0
  · subst h0; rw [Metric.continuousAt_iff]; intro δ hδ
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hdiff_cont.continuousAt δ hδ
    refine ⟨η, hη, fun τ hτ => ?_⟩
    have h1 := hη_bd hτ
    simp only [diff, dist_eq_norm, sub_zero, abs_zero, mul_zero, neg_zero, Complex.ofReal_zero,
      Complex.exp_zero, sub_self, mul_zero] at h1 ⊢
    rw [norm_mul, show ‖(if 0 ≤ τ then (1 : ℂ) else (-1 : ℂ))‖ = 1 by split_ifs <;> simp, one_mul]; exact h1
  · have hsign_cont : ContinuousAt (fun τ : ℝ => if 0 ≤ τ then (1 : ℂ) else (-1 : ℂ)) τ₀ := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (-1 : ℂ)) τ₀).congr
          (Filter.eventually_of_mem (Iio_mem_nhds h) fun τ hτ => by simp [not_le.mpr (Set.mem_Iio.mp hτ)])
      · exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) τ₀).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds h) fun τ hτ => by simp [le_of_lt (Set.mem_Ioi.mp hτ)])
    exact hsign_cont.mul hdiff_cont.continuousAt

/-- Inverse Fourier transform of `hilbertMult ε - hilbertMult R`. -/
lemma fourierIntegralInv_hilbertMult_sub {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (u : ℝ) :
    Real.fourierIntegralInv (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ) u =
      ((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2) - u / (u ^ 2 + R ^ 2)) : ℝ) : ℂ) := by
  rw [Real.fourierIntegralInv_eq]
  have hchar : (fun v : ℝ => Real.fourierChar (inner v u) • (hilbertMult ε v - hilbertMult R v)) = fun v =>
      Complex.exp (2 * Real.pi * Complex.I * (u * v : ℝ)) * hilbertMult ε v -
      Complex.exp (2 * Real.pi * Complex.I * (u * v : ℝ)) * hilbertMult R v := by
    ext v
    rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    simp only [smul_eq_mul, mul_sub]; congr 2 <;> push_cast <;> ring
  have hint_m : ∀ {δ : ℝ}, 0 < δ → Integrable (fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (u * x : ℝ)) * hilbertMult δ x) volume := fun {δ} hδ =>
    (integrable_hilbertMult hδ).norm.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).aestronglyMeasurable).mul
        (measurable_hilbertMult δ).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul, show (2 * Real.pi * Complex.I * (u * x : ℝ) : ℂ) =
            ((2 * Real.pi * (u * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [hchar, integral_sub (hint_m hε) (hint_m hR),
    fourierIntegralInv_hilbertMult hε u, fourierIntegralInv_hilbertMult hR u]
  push_cast; ring

lemma integrable_fourierIntegralInv_hilbertMult_sub {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    Integrable (Real.fourierIntegralInv (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ)) volume := by
  have hR : 0 < R := lt_trans hε hεR
  have hdiff_pos : 0 < R ^ 2 - ε ^ 2 := by nlinarith
  have hg_inv := fourierIntegralInv_hilbertMult_sub hε hR
  refine ((integrable_poissonKernel hR).const_mul ((R ^ 2 - ε ^ 2) / (2 * ε * R))).mono' ?_ (ae_of_all _ fun u => ?_)
  · have hcont : Continuous (Real.fourierIntegralInv (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ)) := by
      rw [show Real.fourierIntegralInv (fun τ : ℝ => hilbertMult ε τ - hilbertMult R τ) = fun u =>
          ((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2) - u / (u ^ 2 + R ^ 2)) : ℝ) : ℂ) from funext hg_inv]
      exact Complex.continuous_ofReal.comp (continuous_const.mul
        ((continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity)).sub
         (continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity))))
    exact hcont.aestronglyMeasurable
  · rw [hg_inv u, Complex.norm_real, Real.norm_eq_abs]
    have halg : Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2) - u / (u ^ 2 + R ^ 2)) =
        ((R ^ 2 - ε ^ 2) / R) * (u / (u ^ 2 + ε ^ 2)) * poissonKernel R u := by
      unfold poissonKernel
      have hd1 : u ^ 2 + ε ^ 2 ≠ 0 := by positivity
      have hd2 : u ^ 2 + R ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2, hR.ne', Real.pi_pos.ne']; ring
    have hpk_nn : 0 ≤ poissonKernel R u := poissonKernel_nonneg hR u
    rw [halg, abs_mul, abs_mul, abs_of_pos (div_pos hdiff_pos hR), abs_of_nonneg hpk_nn]
    have hub : |u / (u ^ 2 + ε ^ 2)| ≤ (2 * ε)⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2),
        div_le_iff₀ (by positivity : 0 < u ^ 2 + ε ^ 2),
        inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * ε)]
      nlinarith [sq_nonneg (|u| - ε), sq_abs u]
    have hnonneg : 0 ≤ (R ^ 2 - ε ^ 2) / R := by positivity
    calc (R ^ 2 - ε ^ 2) / R * |u / (u ^ 2 + ε ^ 2)| * poissonKernel R u
        ≤ (R ^ 2 - ε ^ 2) / R * (2 * ε)⁻¹ * poissonKernel R u := by gcongr
      _ = (R ^ 2 - ε ^ 2) / (2 * ε * R) * poissonKernel R u := by ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
