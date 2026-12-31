import ImplicitAtlas.Specs.Full.GW.NormalizationFrameParts

/-!
# Helpers for Local Normal Form (`XT3_GW_REG_NORM_FRAMES_LOCAL_NORMAL`)

Provides the smooth radial cutoff `radialCut`, the nonvanishing smooth path `unitPath` in `ℂ \ {0}`,
the canonical decomposition `L t = a * t + b * conj t` of real-linear maps on `ℂ`, and the
lower-bound lemma for bijective real-linear maps.
-/

noncomputable section
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal

private lemma normSq_eq_norm_sq (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs]

/-- Smooth radial transition function equal to `0` for `‖t‖ ≤ a` and `1` for `b ≤ ‖t‖`. -/
def radialCut (a b : ℝ) (t : ℂ) : ℝ :=
  Real.smoothTransition ((Complex.normSq t - a ^ 2) / (b ^ 2 - a ^ 2))

lemma contDiff_normSq : ContDiff ℝ ∞ (fun t : ℂ => Complex.normSq t) := by
  have h : (fun t : ℂ => Complex.normSq t) = fun t => t.re * t.re + t.im * t.im := by
    ext t; exact Complex.normSq_apply t
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

lemma contDiff_radialCut (a b : ℝ) : ContDiff ℝ ∞ (radialCut a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_normSq.sub contDiff_const).div_const _)

lemma radialCut_nonneg (a b : ℝ) (t : ℂ) : 0 ≤ radialCut a b t :=
  Real.smoothTransition.nonneg _

lemma radialCut_le_one (a b : ℝ) (t : ℂ) : radialCut a b t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma radialCut_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {t : ℂ} (ht : ‖t‖ ≤ a) :
    radialCut a b t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hnum : Complex.normSq t - a ^ 2 ≤ 0 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg t]
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

lemma radialCut_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {t : ℂ} (ht : b ≤ ‖t‖) :
    radialCut a b t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [one_le_div hden, normSq_eq_norm_sq]
  nlinarith [norm_nonneg t]

/-- Smooth path in `ℂ \ {0}` from `1` (at `s = 0`) to `a` (at `s = 1`) for `a ≠ 0`. -/
def unitPath (a : ℂ) (s : ℝ) : ℂ :=
  (((1 - s) + s * ‖a‖ : ℝ) : ℂ) * Complex.exp ((((s * Complex.arg a : ℝ) : ℂ)) * Complex.I)

lemma contDiff_unitPath (a : ℂ) : ContDiff ℝ ∞ (unitPath a) := by
  unfold unitPath
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (((1 - s) + s * ‖a‖ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp ((((s * Complex.arg a : ℝ) : ℂ)) * Complex.I)) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const)
  exact h1.mul h2

lemma unitPath_zero (a : ℂ) : unitPath a 0 = 1 := by
  simp [unitPath]

lemma unitPath_one (a : ℂ) : unitPath a 1 = a := by
  simp only [unitPath, sub_self, zero_add, one_mul]
  rw [Complex.norm_eq_abs]
  exact Complex.abs_mul_exp_arg_mul_I a

lemma unitPath_ne_zero {a : ℂ} (ha : a ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    unitPath a s ≠ 0 := by
  unfold unitPath
  apply mul_ne_zero
  · exact_mod_cast (show (1 - s) + s * ‖a‖ ≠ 0 by
      have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
      by_cases h : s = 0
      · subst h; norm_num
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
        linarith [mul_pos hspos hna])
  · exact Complex.exp_ne_zero _

/-- Decomposition of any `ℝ`-linear map `L : ℂ →L[ℝ] ℂ` as `L t = a * t + b * conj t`. -/
lemma realLinear_decomp (L : ℂ →L[ℝ] ℂ) :
    ∃ a b : ℂ, ∀ t : ℂ, L t = a * t + b * starRingEnd ℂ t := by
  refine ⟨(L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2, ?_⟩
  intro t
  have ht : t = t.re • (1 : ℂ) + t.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [ht]
  rw [map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- If `L t = a * t + b * conj t` is injective, then `‖a‖ ≠ ‖b‖`. -/
lemma norm_ne_of_injective {L : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (hL : Function.Injective L) (hdecomp : ∀ t, L t = a * t + b * starRingEnd ℂ t) :
    ‖a‖ ≠ ‖b‖ := by
  intro heq
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.mp (by rw [← heq, ha, norm_zero])
    have h1 : L 1 = L 0 := by simp [hdecomp, ha, hb]
    exact one_ne_zero (hL h1)
  · set u : ℂ := -b / a
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, norm_neg, ← heq]
      exact div_self (norm_ne_zero_iff.mpr ha)
    have hu_conj : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, hu_norm]
      norm_num
    by_cases hu1 : u = -1
    · have hba : b = a := by
        have : -b = -a := by
          have := congrArg (· * a) hu1
          simpa [u, div_mul_cancel₀ _ ha] using this
        exact neg_inj.mp this
      have hI : L Complex.I = L 0 := by
        simp [hdecomp, hba]
      exact Complex.I_ne_zero (hL hI)
    · set t : ℂ := 1 + u
      have ht_ne : t ≠ 0 := by
        intro h0
        apply hu1
        linear_combination h0
      have hct : u * starRingEnd ℂ t = t := by
        have : starRingEnd ℂ t = 1 + starRingEnd ℂ u := by simp [t]
        rw [this, mul_add, mul_one, mul_comm u (starRingEnd ℂ u), hu_conj]
        ring
      have hLt : L t = L 0 := by
        rw [hdecomp t, hdecomp 0]
        simp only [mul_zero, map_zero, add_zero]
        have h1 : a * t = -b * starRingEnd ℂ t := by
          conv_lhs => rw [← hct]
          rw [← mul_assoc]
          have : a * u = -b := by simp [u, mul_div_cancel₀ _ ha]
          rw [this]
        rw [h1]
        ring
      exact ht_ne (hL hLt)

/-- Lower bound `c * ‖t‖ ≤ ‖L t‖` for a bijective `ℝ`-linear map `L : ℂ →L[ℝ] ℂ`. -/
lemma exists_lower_bound {L : ℂ →L[ℝ] ℂ} (hL : Function.Bijective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℂ, c * ‖t‖ ≤ ‖L t‖ := by
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let M : ℝ := ‖(e.symm : ℂ →L[ℝ] ℂ)‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun t => ?_⟩
  have h1 : ‖t‖ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖L t‖ := by
    have ht : e.symm (L t) = t := e.symm_apply_apply t
    simpa [ht] using (e.symm : ℂ →L[ℝ] ℂ).le_opNorm (L t)
  have h2 : ‖t‖ ≤ M * ‖L t‖ := by
    dsimp only [M]
    nlinarith [norm_nonneg (L t)]
  calc M⁻¹ * ‖t‖ ≤ M⁻¹ * (M * ‖L t‖) := by gcongr
    _ = ‖L t‖ := inv_mul_cancel_left₀ hM.ne' _

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal
end
