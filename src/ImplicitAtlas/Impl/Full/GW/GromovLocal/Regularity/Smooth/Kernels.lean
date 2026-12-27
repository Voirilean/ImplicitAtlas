import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Interface
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Power integrals on the plane and the regularised Cauchy kernel
-/

noncomputable section
open Set Metric Complex MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

theorem vol_unit : (volume (ball (0:ℂ) 1)).toReal = Real.pi := by
  rw [Complex.volume_ball]
  simp [NNReal.coe_real_pi]

theorem radial_integral (f : ℝ → ℝ) :
    ∫ z : ℂ, f ‖z‖ = 2 * Real.pi * ∫ y in Ioi (0:ℝ), y * f y := by
  rw [integral_fun_norm_addHaar volume f, Complex.finrank_real_complex, vol_unit]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem eqOn_near_rpow (r s : ℝ) :
    EqOn (fun y => y * (Iio r).indicator (fun y => y ^ s) y)
      ((Ioo 0 r).indicator fun y => y ^ (s + 1)) (Ioi 0) := by
  intro y hy
  rw [mem_Ioi] at hy
  by_cases h : y < r
  · have h' : y ∈ Ioo (0:ℝ) r := ⟨hy, h⟩
    simp only [indicator_of_mem h', indicator_of_mem (show y ∈ Iio r from h),
      Real.rpow_add_one hy.ne', mul_comm]
  · have h' : y ∉ Ioo (0:ℝ) r := fun h' => h h'.2
    simp only [indicator_of_not_mem h', indicator_of_not_mem (show y ∉ Iio r from h), mul_zero]

theorem near_rpow {r s : ℝ} (hr : 0 < r) (hs : -2 < s) :
    Integrable (fun z : ℂ => (Iio r).indicator (fun y => y ^ s) ‖z‖) ∧
      ∫ z : ℂ, (Iio r).indicator (fun y => y ^ s) ‖z‖ =
        2 * Real.pi * (r ^ (s + 2) / (s + 2)) := by
  have hs1 : -1 < s + 1 := by linarith
  suffices h : ∫ z : ℂ, (Iio r).indicator (fun y => y ^ s) ‖z‖ =
      2 * Real.pi * (r ^ (s + 2) / (s + 2)) by
    refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
    rw [h]
    have h1 : 0 < r ^ (s + 2) := Real.rpow_pos_of_pos hr _
    have h2 : 0 < s + 2 := by linarith
    have := Real.pi_pos
    positivity
  rw [radial_integral, setIntegral_congr_fun measurableSet_Ioi (eqOn_near_rpow r s),
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hs1),
    Real.zero_rpow (by linarith), sub_zero, show s + 1 + 1 = s + 2 by ring]

theorem eqOn_far_rpow {r : ℝ} (hr : 0 < r) (s : ℝ) :
    EqOn (fun y => y * (Ioi r).indicator (fun y => y ^ s) y)
      ((Ioi r).indicator fun y => y ^ (s + 1)) (Ioi 0) := by
  intro y hy
  rw [mem_Ioi] at hy
  by_cases h : r < y
  · simp only [indicator_of_mem (show y ∈ Ioi r from h), Real.rpow_add_one hy.ne', mul_comm]
  · simp only [indicator_of_not_mem (show y ∉ Ioi r from h), mul_zero]

theorem far_rpow {r s : ℝ} (hr : 0 < r) (hs : s < -2) :
    Integrable (fun z : ℂ => (Ioi r).indicator (fun y => y ^ s) ‖z‖) ∧
      ∫ z : ℂ, (Ioi r).indicator (fun y => y ^ s) ‖z‖ =
        2 * Real.pi * (-(r ^ (s + 2)) / (s + 2)) := by
  have hs1 : s + 1 < -1 := by linarith
  suffices h : ∫ z : ℂ, (Ioi r).indicator (fun y => y ^ s) ‖z‖ =
      2 * Real.pi * (-(r ^ (s + 2)) / (s + 2)) by
    refine ⟨Integrable.of_integral_ne_zero ?_, h⟩
    rw [h]
    have h1 : 0 < r ^ (s + 2) := Real.rpow_pos_of_pos hr _
    have h2 : s + 2 < 0 := by linarith
    have h3 : 0 < -(r ^ (s + 2)) / (s + 2) := div_pos_of_neg_of_neg (by linarith) h2
    have := Real.pi_pos
    exact (mul_pos (by positivity) h3).ne'
  rw [radial_integral, setIntegral_congr_fun measurableSet_Ioi (eqOn_far_rpow hr s),
    setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hr.le), integral_Ioi_rpow_of_lt hs1 hr,
    show s + 1 + 1 = s + 2 by ring]

/-- The regularised Cauchy kernel `conj z / (|z|² + ε²)`. -/
def mker (ε : ℝ) (z : ℂ) : ℂ := conj z / ((‖z‖ ^ 2 + ε ^ 2 : ℝ) : ℂ)

/-- Its square, the regularised Beurling kernel. -/
def kker (ε : ℝ) (z : ℂ) : ℂ := mker ε z ^ 2

theorem mker_zero (z : ℂ) : mker 0 z = z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [mker]
  have h : ((‖z‖ ^ 2 + (0:ℝ) ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [zero_pow two_ne_zero, add_zero, Complex.mul_conj', Complex.norm_eq_abs]
    push_cast
    rfl
  have hc : conj z ≠ 0 := (map_ne_zero _).2 hz
  rw [mker, h, div_eq_mul_inv, mul_inv, mul_comm z⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem kker_zero (z : ℂ) : kker 0 z = (z ^ 2)⁻¹ := by rw [kker, mker_zero, inv_pow]

theorem norm_mker (ε : ℝ) (z : ℂ) : ‖mker ε z‖ = ‖z‖ / (‖z‖ ^ 2 + ε ^ 2) := by
  have h : ‖conj z‖ = ‖z‖ := by
    rw [Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs]
  rw [mker, norm_div, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_kker (ε : ℝ) (z : ℂ) : ‖kker ε z‖ = (‖z‖ / (‖z‖ ^ 2 + ε ^ 2)) ^ 2 := by
  rw [kker, norm_pow, norm_mker]

theorem norm_mker_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖mker ε z‖ ≤ 2 / (‖z‖ + ε) := by
  have h1 : 0 ≤ ‖z‖ := norm_nonneg _
  rw [norm_mker, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - ε)]

theorem norm_mker_le_inv (ε : ℝ) (z : ℂ) : ‖mker ε z‖ ≤ ‖z‖⁻¹ := by
  rw [norm_mker]
  rcases eq_or_lt_of_le (norm_nonneg z) with h | h
  · rw [← h]; simp
  have h2 : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  rw [div_le_iff₀ h2, inv_mul_eq_div, le_div_iff₀ h]
  nlinarith [sq_nonneg ε]

theorem norm_kker_le (ε : ℝ) (z : ℂ) : ‖kker ε z‖ ≤ ‖z‖⁻¹ ^ 2 := by
  rw [kker, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mker_le_inv ε z) 2

theorem mker_neg (ε : ℝ) (z : ℂ) : mker ε (-z) = -mker ε z := by
  simp [mker, neg_div]

theorem kker_neg (ε : ℝ) (z : ℂ) : kker ε (-z) = kker ε z := by
  rw [kker, mker_neg, neg_sq, kker]

theorem kker_mul_I (ε : ℝ) (z : ℂ) : kker ε (I * z) = -kker ε z := by
  have h : ‖I * z‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_eq_abs, Complex.abs_I, one_mul]
  have e : mker ε (I * z) = -I * mker ε z := by
    rw [mker, mker, h, map_mul, conj_I, mul_div_assoc]
  rw [kker, kker, e, mul_pow, neg_sq, I_sq, neg_one_mul]

theorem norm_mker_sub_le {ε : ℝ} (hε : 0 < ε) (a b : ℂ) :
    ‖mker ε a - mker ε b‖ ≤ 4 * ‖a - b‖ / ((‖a‖ + ε) * (‖b‖ + ε)) := by
  set p : ℝ := ‖a‖ ^ 2 + ε ^ 2 with hp
  set q : ℝ := ‖b‖ ^ 2 + ε ^ 2 with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hca : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * conj a := by
    rw [Complex.mul_conj', Complex.norm_eq_abs]; push_cast; rfl
  have hcb : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * conj b := by
    rw [Complex.mul_conj', Complex.norm_eq_abs]; push_cast; rfl
  have hpc : (p : ℂ) = a * conj a + (ε:ℂ) ^ 2 := by rw [hp, ofReal_add, hca, ofReal_pow]
  have hqc : (q : ℂ) = b * conj b + (ε:ℂ) ^ 2 := by rw [hq, ofReal_add, hcb, ofReal_pow]
  have hpne : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  have hqne : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq0.ne'
  have e : mker ε a - mker ε b =
      (conj a * conj b * (b - a) + (ε:ℂ) ^ 2 * (conj a - conj b)) / ((p:ℂ) * q) := by
    rw [mker, mker, ← hp, ← hq, div_sub_div _ _ hpne hqne, hpc, hqc]
    ring
  have hn : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := fun z => by
    rw [Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs]
  have hN : ‖conj a * conj b * (b - a) + (ε:ℂ) ^ 2 * (conj a - conj b)‖ ≤
      ‖a - b‖ * (‖a‖ * ‖b‖ + ε ^ 2) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hn, hn, ← map_sub, hn, norm_sub_rev b,
      Complex.norm_real, Real.norm_of_nonneg hε.le]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0.le,
    Real.norm_of_nonneg hq0.le, div_le_div_iff₀ (by positivity) (by positivity)]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have h1 : (‖a‖ + ε) ^ 2 ≤ 2 * p := by rw [hp]; nlinarith [sq_nonneg (‖a‖ - ε)]
  have h2 : (‖b‖ + ε) ^ 2 ≤ 2 * q := by rw [hq]; nlinarith [sq_nonneg (‖b‖ - ε)]
  have h3 : ‖a‖ * ‖b‖ + ε ^ 2 ≤ (‖a‖ + ε) * (‖b‖ + ε) := by nlinarith
  have h4 : ((‖a‖ + ε) * (‖b‖ + ε)) ^ 2 ≤ 4 * (p * q) := by
    rw [mul_pow]
    refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
  have h5 : (‖a‖ * ‖b‖ + ε ^ 2) * ((‖a‖ + ε) * (‖b‖ + ε)) ≤ 4 * (p * q) := by
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [← pow_two]; exact h4
  calc ‖a - b‖ * (‖a‖ * ‖b‖ + ε ^ 2) * ((‖a‖ + ε) * (‖b‖ + ε))
      = ‖a - b‖ * ((‖a‖ * ‖b‖ + ε ^ 2) * ((‖a‖ + ε) * (‖b‖ + ε))) := by ring
    _ ≤ ‖a - b‖ * (4 * (p * q)) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    _ = 4 * ‖a - b‖ * (p * q) := by ring

theorem norm_kker_sub_le {ε : ℝ} (hε : 0 < ε) (a h : ℂ) (hh : ‖h‖ ≤ ε) :
    ‖kker ε a - kker ε (a - h)‖ ≤ 48 * ‖h‖ / (‖a‖ + ε) ^ 3 := by
  set b := a - h with hb
  have hab : a - b = h := by rw [hb]; abel
  have hA : 0 < ‖a‖ + ε := by positivity
  have hB : 0 < ‖b‖ + ε := by positivity
  have hAB : ‖a‖ + ε ≤ 2 * (‖b‖ + ε) := by
    have h1 : ‖a‖ ≤ ‖b‖ + ‖h‖ := by
      have := norm_add_le b h
      rwa [show b + h = a by rw [hb]; abel] at this
    linarith [norm_nonneg b]
  have h1 := norm_mker_sub_le hε a b
  rw [hab] at h1
  have h2 := (norm_add_le (mker ε a) (mker ε b)).trans
    (add_le_add (norm_mker_le hε a) (norm_mker_le hε b))
  have h3 : 2 / (‖b‖ + ε) ≤ 4 / (‖a‖ + ε) := by
    rw [div_le_div_iff₀ hB hA]; linarith
  have h4 : 4 * ‖h‖ / ((‖a‖ + ε) * (‖b‖ + ε)) ≤ 8 * ‖h‖ / (‖a‖ + ε) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hAB (mul_nonneg (norm_nonneg h) hA.le)
    nlinarith
  have e : kker ε a - kker ε b = (mker ε a - mker ε b) * (mker ε a + mker ε b) := by
    rw [kker, kker]; ring
  rw [e, norm_mul]
  refine (mul_le_mul (h1.trans h4) (h2.trans (add_le_add le_rfl h3)) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp
  ring

theorem norm_kker_sub_zero_le (ε : ℝ) (z : ℂ) :
    ‖kker 0 z - kker ε z‖ ≤ ‖z‖⁻¹ ^ 2 ∧ ‖kker 0 z - kker ε z‖ ≤ 2 * ε ^ 2 * ‖z‖⁻¹ ^ 4 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [kker, mker]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ with hrdef
  have hs : 0 < r ^ 2 + ε ^ 2 := by positivity
  have e : kker 0 z - kker ε z =
      conj z ^ 2 * (((r ^ 2)⁻¹ ^ 2 - (r ^ 2 + ε ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [kker, kker, mker, mker, ← hrdef, zero_pow two_ne_zero, add_zero]
    push_cast
    ring
  have hd : 0 ≤ (r ^ 2)⁻¹ ^ 2 - (r ^ 2 + ε ^ 2)⁻¹ ^ 2 := by
    refine sub_nonneg.2 (pow_le_pow_left₀ (inv_nonneg.2 hs.le) ?_ 2)
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have hc : ‖conj z‖ = r := by
    rw [Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs]
  rw [e, norm_mul, norm_pow, hc, Complex.norm_real, Real.norm_of_nonneg hd]
  constructor
  · have h1 : r ^ 2 * (r ^ 2)⁻¹ ^ 2 = r⁻¹ ^ 2 := by
      field_simp
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  · have h2 : (r ^ 2)⁻¹ ^ 2 - (r ^ 2 + ε ^ 2)⁻¹ ^ 2 ≤ 2 * ε ^ 2 * (r ^ 2)⁻¹ ^ 3 := by
      have key : ∀ a e : ℝ, 0 < a → 0 ≤ e → a⁻¹ ^ 2 - (a + e)⁻¹ ^ 2 ≤ 2 * e * a⁻¹ ^ 3 := by
        intro a e ha he
        have hae : 0 < a + e := by linarith
        have h0 : a⁻¹ ^ 2 - (a + e)⁻¹ ^ 2 = e * (2 * a + e) / (a ^ 2 * (a + e) ^ 2) := by
          field_simp
          ring
        have h1 : 2 * e * a⁻¹ ^ 3 = 2 * e / a ^ 3 := by
          rw [inv_pow, div_eq_mul_inv]
        rw [h0, h1, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (2 * a + e) * a ≤ 2 * (a + e) ^ 2 := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg he (pow_nonneg ha.le 2))
        nlinarith
      exact key _ _ (by positivity) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
