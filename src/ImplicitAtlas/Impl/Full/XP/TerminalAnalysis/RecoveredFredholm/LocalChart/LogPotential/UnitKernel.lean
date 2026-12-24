import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL

/-- Difference of the two logarithmic Green kernels. -/
def logDifference (x y z : PlaneCoord) : ℝ := Real.log ‖x - z‖ - Real.log ‖y - z‖

private theorem singular_lt_top {s R : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫⁻ w in closedBall (0 : PlaneCoord) R, ENNReal.ofReal (‖w‖ ^ (-s)) < ∞ := by
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (closedBall (0 : PlaneCoord) R))
    (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg w) _)
    (measurable_norm.pow_const (-s)).aemeasurable]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · refine lt_of_le_of_lt (lintegral_mono fun t => show
      (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
        ≤ volume (closedBall (0 : PlaneCoord) R) from ?_) ?_
    · exact le_trans (measure_mono (subset_univ _)) (by rw [Measure.restrict_apply_univ])
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top measure_closedBall_lt_top ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
  · have hb : ∀ t ∈ Ioi (1 : ℝ),
        (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
          ≤ ENNReal.ofReal (t ^ (-(2 / s))) * volume (ball (0 : PlaneCoord) 1) := by
      intro t ht
      have ht0 : 0 < t := lt_trans one_pos ht
      have hsub : {w : PlaneCoord | t < ‖w‖ ^ (-s)} ⊆ closedBall 0 (t ^ (-(1 / s))) := by
        intro w hw
        rw [mem_closedBall_zero_iff]
        rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
        · rw [← h0]
          exact Real.rpow_nonneg ht0.le _
        · have := Real.rpow_lt_rpow_of_neg ht0 hw
            (show -(1 / s) < 0 by rw [neg_lt_zero]; positivity)
          rw [← Real.rpow_mul (norm_nonneg w), show -s * -(1 / s) = 1 by field_simp,
            Real.rpow_one] at this
          exact this.le
      refine le_trans (Measure.restrict_apply_le _ _) (le_trans (measure_mono hsub) ?_)
      rw [Measure.addHaar_closedBall volume _ (Real.rpow_nonneg ht0.le _),
        finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      apply le_of_eq
      congr 3
      push_cast
      ring
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hb) ?_
    rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    refine ENNReal.mul_lt_top ?_ measure_ball_lt_top
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(2 / s))) (Ioi 1) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ one_pos
      rw [neg_lt_neg_iff, one_lt_div hs0]
      exact hs2
    exact hint.setLIntegral_lt_top

private theorem far_lt_top {r : ℝ} (hr : 2 < r) :
    ∫⁻ w in (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-r)) < ∞ := by
  have hi : Integrable (fun w : PlaneCoord => (1 + ‖w‖) ^ (-r)) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hr)
  have hle : ∀ w ∈ (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-r)) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ r) * ENNReal.ofReal ((1 + ‖w‖) ^ (-r)) := by
    intro w hw
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (3 / 2 : ℝ) ^ r * (1 + ‖w‖) ^ (-r) = ((1 + ‖w‖) / (3 / 2)) ^ (-r) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), div_inv_eq_mul, mul_comm]
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall.compl hle) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hi.lintegral_lt_top



private lemma log_pow_near {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hr4 : r ≤ 4) :
    |Real.log r| ^ q ≤ q ^ q * r ^ (-1 : ℝ) + (4 : ℝ) ^ q := by
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · rw [← hr0, Real.log_zero, abs_zero, Real.zero_rpow hq.ne']
    positivity
  by_cases h1 : r ≤ 1
  · rw [abs_of_nonpos (Real.log_nonpos hr h1)]
    have h := Real.log_le_rpow_div (inv_nonneg.mpr hr) (one_div_pos.mpr hq)
    rw [Real.log_inv, Real.inv_rpow hr] at h
    have hbound : -Real.log r ≤ q * r ^ (- (1/q)) := by
      rw [Real.rpow_neg hr]
      convert h using 1 <;> field_simp <;> ring
    have hpow := Real.rpow_le_rpow (neg_nonneg.mpr (Real.log_nonpos hr h1)) hbound hq.le
    rw [Real.mul_rpow hq.le (Real.rpow_nonneg hr _), ← Real.rpow_mul hr,
      show -(1 / q) * q = -1 by field_simp] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _))
  · have hlog := Real.log_nonneg (le_of_not_ge h1)
    rw [abs_of_nonneg hlog]
    exact (Real.rpow_le_rpow hlog ((Real.log_le_self hr).trans hr4) hq.le).trans
      (le_add_of_nonneg_left (by positivity))

private theorem log_near_lt_top {q : ℝ} (hq : 0 < q) {R : ℝ} (hR : R ≤ 4) :
    ∫⁻ w in closedBall (0 : PlaneCoord) R, ENNReal.ofReal (|Real.log ‖w‖| ^ q) < ∞ := by
  have hle : ∀ w ∈ closedBall (0 : PlaneCoord) R,
      ENNReal.ofReal (|Real.log ‖w‖| ^ q) ≤
        ENNReal.ofReal (q ^ q) * ENNReal.ofReal (‖w‖ ^ (-1 : ℝ)) +
          ENNReal.ofReal ((4 : ℝ) ^ q) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (log_pow_near hq (norm_nonneg _) (hw.trans hR))
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall hle) ?_
  rw [lintegral_add_left (measurable_const.mul (measurable_norm.pow_const _).ennreal_ofReal),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (singular_lt_top one_pos one_lt_two),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top⟩

private lemma log_diff_le_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    |Real.log a - Real.log b| ≤ (a-b)/b := by
  have hlog : Real.log b ≤ Real.log a :=
    Real.strictMonoOn_log.monotoneOn hb ha hba
  rw [abs_of_nonneg (sub_nonneg.mpr hlog), ← Real.log_div ha.ne' hb.ne']
  calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (a-b)/b := by field_simp

private lemma log_diff_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a-b| / min a b := by
  rcases le_total b a with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_diff_le_of_le ha hb h
  · rw [min_eq_left h, abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_diff_le_of_le hb ha h

private lemma norm_logDifference_far (u z : PlaneCoord) (hu : ‖u‖ = 1) (hz : 3 < ‖z‖) :
    ‖logDifference u 0 z‖ ≤ 2 * ‖z‖⁻¹ := by
  have hz0 : 0 < ‖z‖ := by linarith
  have ha : ‖z‖ - 1 ≤ ‖u-z‖ := by
    have h := norm_sub_norm_le z u
    rw [hu, norm_sub_rev] at h
    exact h
  have ha0 : 0 < ‖u-z‖ := by linarith
  have hab : |‖u-z‖ - ‖z‖| ≤ 1 := by
    have h := abs_norm_sub_norm_le (u-z) (-z)
    simpa [norm_neg, hu] using h
  have hmin : ‖z‖ / 2 ≤ min ‖u-z‖ ‖z‖ := le_min (by linarith) (by linarith)
  have hmin0 : 0 < min ‖u-z‖ ‖z‖ := by linarith
  simp only [logDifference, zero_sub, norm_neg, Real.norm_eq_abs]
  calc |Real.log ‖u-z‖ - Real.log ‖z‖| ≤ |‖u-z‖ - ‖z‖| / min ‖u-z‖ ‖z‖ :=
    log_diff_le ha0 hz0
    _ ≤ 1 / min ‖u-z‖ ‖z‖ := div_le_div_of_nonneg_right hab hmin0.le
    _ ≤ 2 * ‖z‖⁻¹ := by
      rw [div_le_iff₀ hmin0, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hz0]
      linarith

private lemma rpow_add_bound {q : ℝ} (hq : 0 < q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^q ≤ (2:ℝ)^q * (a^q+b^q) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h2 : (max a b)^q ≤ a^q + b^q := by
    rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
    · rw [h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  calc (a+b)^q ≤ (2 * max a b)^q := Real.rpow_le_rpow (by positivity) h1 hq.le
    _ = (2:ℝ)^q * (max a b)^q := Real.mul_rpow (by norm_num) (le_trans ha (le_max_left _ _))
    _ ≤ (2:ℝ)^q * (a^q+b^q) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma measurable_logDifference (x y : PlaneCoord) : Measurable (logDifference x y) :=
  (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).sub
    (Real.measurable_log.comp (measurable_const.sub measurable_id).norm)

private theorem unit_integral_bound {q : ℝ} (hq : 2 < q) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ u : PlaneCoord, ‖u‖ = 1 →
      ∫⁻ z, ENNReal.ofReal (‖logDifference u 0 z‖ ^ q) ≤ M := by
  have hq0 : 0 < q := by linarith
  set c := ENNReal.ofReal ((2 : ℝ) ^ q) with hc
  set I3 := ∫⁻ w in closedBall (0 : PlaneCoord) 3, ENNReal.ofReal (|Real.log ‖w‖| ^ q) with hI3
  set I4 := ∫⁻ w in closedBall (0 : PlaneCoord) 4, ENNReal.ofReal (|Real.log ‖w‖| ^ q) with hI4
  set J := ∫⁻ w in (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-q)) with hJ
  refine ⟨c * (I3 + I4) + c * J, ?_, fun u hu => ?_⟩
  · exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨log_near_lt_top hq0 (by norm_num), log_near_lt_top hq0 le_rfl⟩),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (far_lt_top hq)⟩
  have hm0 : Measurable fun z : PlaneCoord => ENNReal.ofReal (|Real.log ‖z‖| ^ q) :=
    ((Real.measurable_log.comp measurable_norm).abs.pow_const _).ennreal_ofReal
  have hm : Measurable fun z : PlaneCoord => ENNReal.ofReal (|Real.log ‖z-u‖| ^ q) :=
    hm0.comp (measurable_id.sub_const _)
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : PlaneCoord)) (ε := 3))]
  refine add_le_add ?_ ?_
  · have hle : ∀ z : PlaneCoord, ENNReal.ofReal (‖logDifference u 0 z‖ ^ q) ≤
        c * (ENNReal.ofReal (|Real.log ‖z‖| ^ q) + ENNReal.ofReal (|Real.log ‖z-u‖| ^ q)) := by
      intro z
      rw [hc, ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h : ‖logDifference u 0 z‖ ≤ |Real.log ‖z‖| + |Real.log ‖z-u‖| := by
        unfold logDifference
        rw [zero_sub, norm_neg, norm_sub_rev u z, Real.norm_eq_abs, add_comm]
        exact abs_sub _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) h hq0.le).trans
        (rpow_add_bound hq0 _ _ (abs_nonneg _) (abs_nonneg _))
    have hshift : ∫⁻ z in closedBall (0 : PlaneCoord) 3,
        ENNReal.ofReal (|Real.log ‖z-u‖| ^ q) ≤ I4 := by
      set Φ := (closedBall (0 : PlaneCoord) 4).indicator
        (fun w => ENNReal.ofReal (|Real.log ‖w‖| ^ q)) with hΦ
      have h1 : ∫⁻ z in closedBall (0 : PlaneCoord) 3,
          ENNReal.ofReal (|Real.log ‖z-u‖| ^ q) ≤ ∫⁻ z, Φ (z-u) := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ closedBall (0 : PlaneCoord) 3
        · have hz' : z-u ∈ closedBall (0 : PlaneCoord) 4 := by
            rw [mem_closedBall_zero_iff] at hz ⊢
            exact (norm_sub_le _ _).trans (by rw [hu]; linarith)
          rw [indicator_of_mem hz, hΦ, indicator_of_mem hz']
        · rw [indicator_of_not_mem hz]
          exact zero_le _
      refine h1.trans_eq ?_
      rw [lintegral_sub_right_eq_self Φ u, hΦ, lintegral_indicator measurableSet_closedBall]
    calc ∫⁻ z in closedBall (0 : PlaneCoord) 3, ENNReal.ofReal (‖logDifference u 0 z‖ ^ q)
        ≤ ∫⁻ z in closedBall (0 : PlaneCoord) 3,
          c * (ENNReal.ofReal (|Real.log ‖z‖| ^ q) + ENNReal.ofReal (|Real.log ‖z-u‖| ^ q)) :=
          lintegral_mono hle
      _ = c * (I3 + ∫⁻ z in closedBall (0 : PlaneCoord) 3, ENNReal.ofReal (|Real.log ‖z-u‖| ^ q)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm0]
      _ ≤ c * (I3 + I4) := mul_le_mul_left' (add_le_add_left hshift _) _
  · have hle : ∀ z ∈ (closedBall (0 : PlaneCoord) 3)ᶜ,
        ENNReal.ofReal (‖logDifference u 0 z‖ ^ q) ≤ c * ENNReal.ofReal (‖z‖ ^ (-q)) := by
      intro z hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      rw [hc, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (Real.rpow_le_rpow (norm_nonneg _) (norm_logDifference_far u z hu hz) hq0.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (norm_nonneg _),
        Real.rpow_neg (norm_nonneg _)]
    refine (setLIntegral_mono' measurableSet_closedBall.compl hle).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hs : (closedBall (0 : PlaneCoord) 3)ᶜ ⊆ (closedBall (0 : PlaneCoord) 2)ᶜ := by
      intro z hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz ⊢
      linarith
    refine mul_le_mul_left' ?_ _
    rw [hJ, ← lintegral_indicator measurableSet_closedBall.compl,
      ← lintegral_indicator measurableSet_closedBall.compl]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ (closedBall (0 : PlaneCoord) 3)ᶜ
    · rw [indicator_of_mem hz, indicator_of_mem (hs hz)]
    · rw [indicator_of_not_mem hz]
      exact zero_le _

theorem logDifferenceUnitBound : ∀ q : ℝ≥0∞, 2 < q → q < ∞ → ∃ C : ℝ, 0 < C ∧
    ∀ u : PlaneCoord, ‖u‖ = 1 →
    Memℒp (logDifference u 0) q volume ∧ (eLpNorm (logDifference u 0) q volume).toReal ≤ C := by
  intro q hq hqtop
  have hqR : 2 < q.toReal := by
    have h := ENNReal.toReal_strict_mono hqtop.ne hq
    simpa using h
  have hq0 : 0 < q.toReal := by linarith
  have hqne : q ≠ 0 := (lt_trans two_pos hq).ne'
  obtain ⟨M, hM, hbound⟩ := unit_integral_bound hqR
  refine ⟨M.toReal ^ (1 / q.toReal) + 1, by positivity, ?_⟩
  intro u hu
  have hm := measurable_logDifference u 0
  have hi : Integrable (fun z => ‖logDifference u 0 z‖ ^ q.toReal) volume :=
    ⟨(hm.norm.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)).2
        ((hbound u hu).trans_lt hM)⟩
  have hmem : Memℒp (logDifference u 0) q volume :=
    (integrable_norm_rpow_iff hm.aestronglyMeasurable hqne hqtop.ne).1 hi
  refine ⟨hmem, ?_⟩
  have hI : ∫ z, ‖logDifference u 0 z‖ ^ q.toReal ≤ M.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      (hm.norm.pow_const _).aestronglyMeasurable]
    exact ENNReal.toReal_mono hM.ne (hbound u hu)
  rw [hmem.eLpNorm_eq_integral_rpow_norm hqne hqtop.ne,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
  rw [one_div]
  exact (Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _)
    hI (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
