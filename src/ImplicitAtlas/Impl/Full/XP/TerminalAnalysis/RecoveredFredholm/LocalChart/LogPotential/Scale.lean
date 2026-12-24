import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.UnitKernel

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential

open ImplicitAtlas.Full.EL MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private theorem measurable_logDifference (x y : PlaneCoord) :
    Measurable (logDifference x y) :=
  ((continuous_const.sub continuous_id).norm.measurable.log).sub
    ((continuous_const.sub continuous_id).norm.measurable.log)

private theorem ae_ne_point (x : PlaneCoord) :
    ∀ᵐ z ∂(volume : Measure PlaneCoord), z ≠ x := by
  rw [ae_iff]
  simpa using (measure_singleton x : (volume : Measure PlaneCoord) {x} = 0)

/-- Logarithmic difference is invariant under common dilation off its two poles. -/
private theorem logDifference_dilation (h : PlaneCoord) {d : ℝ} (hd : 0 < d)
    (w : PlaneCoord) (hw : w ≠ 0) (hwu : w ≠ d⁻¹ • h) :
    logDifference h 0 (d • w) = logDifference (d⁻¹ • h) 0 w := by
  let u : PlaneCoord := d⁻¹ • h
  have hu : d • u = h := smul_inv_smul₀ hd.ne' h
  have hsub : h - d • w = d • (u-w) := by rw [smul_sub, hu]
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have huw : ‖u-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hwu))
  unfold logDifference
  rw [hsub, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg hd.le, Real.log_mul hd.ne' huw, Real.log_mul hd.ne' hw']
  change Real.log d + Real.log ‖u-w‖ - (Real.log d + Real.log ‖w‖) = _
  ring

private theorem logDifference_translate (x y z : PlaneCoord) :
    logDifference x y z = logDifference (y-x) 0 (y-z) := by
  unfold logDifference
  have h1 : y-x-(y-z) = -(x-z) := by abel
  rw [h1, norm_neg, zero_sub, norm_neg]

private theorem logDifference_power_integral (x y : PlaneCoord) (hxy : x ≠ y) (Q : ℝ) :
    (∫⁻ z, ‖logDifference x y z‖ₑ ^ Q ∂volume) =
      ENNReal.ofReal (‖x-y‖ ^ 2) *
        ∫⁻ w, ‖logDifference (‖x-y‖⁻¹ • (y-x)) 0 w‖ₑ ^ Q ∂volume := by
  let h := y-x
  let d : ℝ := ‖x-y‖
  let u : PlaneCoord := d⁻¹ • h
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let Φ : PlaneCoord → ℝ≥0∞ := fun z => ‖logDifference h 0 z‖ₑ ^ Q
  have hΦm : Measurable Φ := ((measurable_logDifference h 0).enorm).pow_const Q
  have htr : (∫⁻ z, ‖logDifference x y z‖ₑ ^ Q ∂volume) = ∫⁻ w, Φ w ∂volume := by
    rw [← (Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) y).lintegral_comp hΦm]
    exact lintegral_congr fun z => by unfold Φ h; rw [logDifference_translate x y z]
  have hmap : (∫⁻ w, Φ (d • w) ∂volume) =
      ENNReal.ofReal ((d ^ 2)⁻¹) * ∫⁻ z, Φ z ∂volume := by
    rw [← lintegral_map hΦm (measurable_const_smul d),
      Measure.map_addHaar_smul (volume : Measure PlaneCoord) hd.ne',
      lintegral_smul_measure, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  have hs : (∫⁻ w, Φ (d • w) ∂volume) =
      ∫⁻ w, ‖logDifference u 0 w‖ₑ ^ Q ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_ne_point 0, ae_ne_point u] with w hw hwu
    unfold Φ u
    rw [logDifference_dilation h hd w hw hwu]
  have hc : ENNReal.ofReal (d ^ 2) * ENNReal.ofReal ((d ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  rw [htr]
  change _ = ENNReal.ofReal (d ^ 2) * ∫⁻ w, ‖logDifference u 0 w‖ₑ ^ Q ∂volume
  calc
    ∫⁻ w, Φ w ∂volume =
        ENNReal.ofReal (d ^ 2) * ENNReal.ofReal ((d ^ 2)⁻¹) * ∫⁻ w, Φ w ∂volume := by
        rw [hc, one_mul]
    _ = ENNReal.ofReal (d ^ 2) * (∫⁻ w, Φ (d • w) ∂volume) := by rw [hmap, mul_assoc]
    _ = _ := by rw [hs]

/-- Exact scaled Lp norm, including genuine finite measure membership. -/
theorem logDifferenceBound :
    ∀ q : ℝ≥0∞, 2 < q → q < ∞ → ∃ C : ℝ, 0 < C ∧ ∀ x y : PlaneCoord,
    Memℒp (logDifference x y) q volume ∧
    (eLpNorm (logDifference x y) q volume).toReal ≤ C * ‖x - y‖ ^ (2 / q.toReal) := by
  intro q hq2 hqtop
  have hq0 : q ≠ 0 := (lt_trans two_pos hq2).ne'
  have hQ2 : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop.ne hq2
  have hQ0 : 0 < q.toReal := by linarith
  obtain ⟨C, hC, hunit⟩ := logDifferenceUnitBound q hq2 hqtop
  refine ⟨C, hC, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hzero : logDifference x x = 0 := by funext z; simp [logDifference]
    rw [hzero]
    refine ⟨Memℒp.zero, ?_⟩
    simp [eLpNorm_zero]
    positivity
  let u : PlaneCoord := ‖x-y‖⁻¹ • (y-x)
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), norm_sub_rev y x,
      inv_mul_cancel₀ hd.ne']
  obtain ⟨hm, hbound⟩ := hunit u hu
  have hscale : eLpNorm (logDifference x y) q volume =
      ENNReal.ofReal (‖x-y‖ ^ (2 / q.toReal)) * eLpNorm (logDifference u 0) q volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hq0 hqtop.ne,
      logDifference_power_integral x y hxy,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q.toReal),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity : 0 ≤ 1 / q.toReal),
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    rw [eLpNorm_eq_lintegral_rpow_enorm hq0 hqtop.ne]
    norm_num [div_eq_mul_inv, u]
  refine ⟨⟨(measurable_logDifference x y).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top
  · rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
