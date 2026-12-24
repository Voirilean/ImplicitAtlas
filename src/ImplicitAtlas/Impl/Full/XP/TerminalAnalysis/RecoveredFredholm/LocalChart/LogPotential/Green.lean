import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz.Basic

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
open ImplicitAtlas.Full.EL MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology BigOperators
open Riesz

def planeLaplacian (g : PlaneCoord → ℝ) (z : PlaneCoord) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fderiv ℝ g) z (planeDir i) (planeDir i)

/- The layer-cake argument below is the same genuine local singular-power estimate
   used in Riesz.Basic. Here only its exponent-one case is needed. -/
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


private theorem integrableOn_singular (R : ℝ) :
    IntegrableOn (fun w : PlaneCoord => ‖w‖ ^ (-(1 : ℝ))) (closedBall 0 R) volume :=
  ⟨(measurable_norm.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg w) _)).2
      (singular_lt_top one_pos one_lt_two)⟩



private def logReg (x : PlaneCoord) (e : ℝ) (z : PlaneCoord) : ℝ :=
  (1 / 2) * Real.log (‖x-z‖ ^ 2 + e)

private def kernelReg (x : PlaneCoord) (e : ℝ) (i : Fin 2) (z : PlaneCoord) : ℝ :=
  (x-z) i / (‖x-z‖ ^ 2 + e)

private theorem logReg_deriv (x : PlaneCoord) {e : ℝ} (he : 0 < e)
    (z : PlaneCoord) :
    HasFDerivAt (logReg x e)
      ((-(‖x-z‖ ^ 2 + e)⁻¹) • innerSL ℝ (x-z)) z := by
  have h := ((hasFDerivAt_id z).const_sub x).norm_sq.add_const e
  have hp : ‖x-z‖ ^ 2 + e ≠ 0 := by positivity
  have h' := (h.log hp).const_mul (1 / 2 : ℝ)
  convert h' using 1
  ext w
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply]
  ring

private theorem logReg_cont (x : PlaneCoord) {e : ℝ} (he : 0 < e) :
    Continuous (logReg x e) :=
  continuous_iff_continuousAt.mpr (fun z => (logReg_deriv x he z).continuousAt)

private theorem logReg_deriv_apply (x : PlaneCoord) {e : ℝ} (he : 0 < e)
    (i : Fin 2) (z : PlaneCoord) :
    fderiv ℝ (logReg x e) z (planeDir i) = -kernelReg x e i z := by
  rw [(logReg_deriv x he z).fderiv]
  rw [ContinuousLinearMap.smul_apply]
  change -(‖x-z‖ ^ 2 + e)⁻¹ * inner (x-z) (planeDir i) = _
  rw [planeDir, EuclideanSpace.inner_single_right]
  simp [kernelReg, div_eq_mul_inv, mul_comm]

private def eps (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_le (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  apply inv_le_one_of_one_le₀
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  linarith

private theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

private theorem ae_ne_point (x : PlaneCoord) :
    ∀ᵐ z ∂(volume : Measure PlaneCoord), z ≠ x := by
  rw [ae_iff]
  simpa using (measure_singleton x : (volume : Measure PlaneCoord) {x} = 0)

private theorem logReg_lim (x z : PlaneCoord) (hz : z ≠ x) :
    Tendsto (fun n => logReg x (eps n) z) atTop (𝓝 (Real.log ‖x-z‖)) := by
  have hr : ‖x-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hs : Tendsto (fun n => ‖x-z‖ ^ 2 + eps n) atTop (𝓝 (‖x-z‖ ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add eps_tendsto
  have h := (Real.continuousAt_log (pow_ne_zero 2 hr)).tendsto.comp hs
  have h' := (tendsto_const_nhds (x := (1/2 : ℝ))).mul h
  simpa [logReg, Real.log_pow] using h'

private theorem kernelReg_lim (x z : PlaneCoord) (hz : z ≠ x) (i : Fin 2) :
    Tendsto (fun n => kernelReg x (eps n) i z) atTop
      (𝓝 (((‖x-z‖ ^ 2)⁻¹ • (x-z)) i)) := by
  have hr : ‖x-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hs : Tendsto (fun n => ‖x-z‖ ^ 2 + eps n) atTop (𝓝 (‖x-z‖ ^ 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add eps_tendsto
  have h := (tendsto_const_nhds (x := (x-z) i)).div hs (pow_ne_zero 2 hr)
  simpa [kernelReg, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private theorem logReg_norm_le (x z : PlaneCoord) (hz : z ≠ x) (n : ℕ) :
    ‖logReg x (eps n) z‖ ≤ ‖x-z‖⁻¹ + ‖x-z‖ ^ 2 + 1 := by
  have hr : 0 < ‖x-z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hp : 0 < ‖x-z‖ ^ 2 + eps n := add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)
  have hlow : 2 * Real.log ‖x-z‖ ≤ Real.log (‖x-z‖ ^ 2 + eps n) := by
    rw [← (show Real.log (‖x-z‖ ^ 2) = 2 * Real.log ‖x-z‖ by simpa only [Nat.cast_ofNat] using Real.log_pow ‖x-z‖ 2)]
    exact Real.log_le_log (by positivity) (by linarith [eps_pos n])
  have hl := Real.log_le_self (show 0 ≤ ‖x-z‖⁻¹ by positivity)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_self hp.le
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> unfold logReg <;> linarith [eps_le n, sq_nonneg ‖x-z‖, inv_nonneg.mpr hr.le]

private theorem kernelReg_norm_le (x z : PlaneCoord) (hz : z ≠ x) (n : ℕ) (i : Fin 2) :
    ‖kernelReg x (eps n) i z‖ ≤ ‖x-z‖⁻¹ := by
  have hr : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hp : 0 < ‖x-z‖ ^ 2 + eps n := add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)
  unfold kernelReg
  rw [norm_div, Real.norm_of_nonneg hp.le]
  apply (div_le_iff₀ hp).2
  have hi : ‖(x-z) i‖ ≤ ‖x-z‖ := by
    rw [EuclideanSpace.norm_eq]
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (fun j _ => sq_nonneg (‖(x-z) j‖)) (Finset.mem_univ i)
  calc
    ‖(x-z) i‖ ≤ ‖x-z‖ := hi
    _ = ‖x-z‖⁻¹ * ‖x-z‖ ^ 2 := by field_simp <;> ring
    _ ≤ _ := by gcongr; linarith [eps_pos n]

private theorem log_norm_le (x z : PlaneCoord) (hz : z ≠ x) :
    ‖Real.log ‖x-z‖‖ ≤ ‖x-z‖⁻¹ + ‖x-z‖ ^ 2 + 1 := by
  apply le_of_tendsto (logReg_lim x z hz).norm
  exact Eventually.of_forall (logReg_norm_le x z hz)

private theorem kernel_norm_le (x z : PlaneCoord) (hz : z ≠ x) (i : Fin 2) :
    ‖((‖x-z‖ ^ 2)⁻¹ • (x-z)) i‖ ≤ ‖x-z‖⁻¹ := by
  apply le_of_tendsto (kernelReg_lim x z hz i).norm
  exact Eventually.of_forall (fun n => kernelReg_norm_le x z hz n i)

private def majorant (w : PlaneCoord) : ℝ := ‖w‖⁻¹ + ‖w‖ ^ 2 + 1

private theorem majorant_nonneg (w : PlaneCoord) : 0 ≤ majorant w := by
  unfold majorant; positivity

private theorem majorant_integrableOn (R : ℝ) :
    IntegrableOn majorant (closedBall 0 R) volume := by
  have h1 : IntegrableOn (fun w : PlaneCoord => ‖w‖⁻¹) (closedBall 0 R) volume := by
    simpa only [Real.rpow_neg_one] using integrableOn_singular R
  have h2 : IntegrableOn (fun w : PlaneCoord => ‖w‖ ^ 2 + 1) (closedBall 0 R) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : PlaneCoord) R) ((continuous_norm.pow 2).add continuous_const).continuousOn
  have heq : majorant = (fun w : PlaneCoord => ‖w‖⁻¹) + (fun w => ‖w‖ ^ 2 + 1) := by
    funext w
    simp [majorant, add_assoc]
  rw [heq]
  exact h1.add h2

private theorem compact_dominating (h : PlaneCoord → ℝ) (hh : Continuous h)
    (hc : HasCompactSupport h) (x : PlaneCoord) :
    ∃ B : PlaneCoord → ℝ, Integrable B volume ∧
      ∀ z, ‖h z‖ * majorant (x-z) ≤ B z := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hh
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
  let B0 : PlaneCoord → ℝ := (closedBall (0 : PlaneCoord) (R + ‖x‖)).indicator
    (fun w => max M 0 * majorant w)
  have hB0 : Integrable B0 volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((majorant_integrableOn _).const_mul _)
  refine ⟨fun z => B0 (x-z), hB0.comp_sub_left x, fun z => ?_⟩
  by_cases hz : x-z ∈ closedBall (0 : PlaneCoord) (R + ‖x‖)
  · change _ ≤ B0 (x-z)
    simp only [B0, indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (majorant_nonneg _)
  · have hzero : h z = 0 := by
      by_contra hne
      have hzz := hR (subset_tsupport h hne)
      rw [mem_closedBall_zero_iff] at hzz hz
      exact hz ((norm_sub_le _ _).trans (by linarith))
    change _ ≤ B0 (x-z)
    simp only [B0, indicator_of_not_mem hz, hzero, norm_zero, zero_mul, le_refl]

private theorem log_mul_lim (h : PlaneCoord → ℝ) (hh : Continuous h)
    (hc : HasCompactSupport h) (x : PlaneCoord) :
    Integrable (fun z => Real.log ‖x-z‖ * h z) volume ∧
    Tendsto (fun n => ∫ z, logReg x (eps n) z * h z) atTop
      (𝓝 (∫ z, Real.log ‖x-z‖ * h z)) := by
  obtain ⟨B, hB, hdom⟩ := compact_dominating h hh hc x
  constructor
  · apply hB.mono'
    · exact ((Real.measurable_log.comp ((continuous_const.sub continuous_id).norm.measurable)).mul
        hh.measurable).aestronglyMeasurable
    · filter_upwards [ae_ne_point x] with z hz
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (log_norm_le x z hz) (norm_nonneg _)).trans (hdom z)
  · refine tendsto_integral_of_dominated_convergence B (fun n => ?_) hB (fun n => ?_) ?_
    · exact ((logReg_cont x (eps_pos n)).mul hh).aestronglyMeasurable
    · filter_upwards [ae_ne_point x] with z hz
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (logReg_norm_le x z hz n) (norm_nonneg _)).trans (hdom z)
    · filter_upwards [ae_ne_point x] with z hz
      exact (logReg_lim x z hz).mul tendsto_const_nhds

private theorem kernel_mul_lim (h : PlaneCoord → ℝ) (hh : Continuous h)
    (hc : HasCompactSupport h) (x : PlaneCoord) (i : Fin 2) :
    Integrable (fun z => ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * h z) volume ∧
    Tendsto (fun n => ∫ z, kernelReg x (eps n) i z * h z) atTop
      (𝓝 (∫ z, ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * h z)) := by
  obtain ⟨B, hB, hdom⟩ := compact_dominating h hh hc x
  have hm : Measurable (fun z : PlaneCoord => ((‖x-z‖ ^ 2)⁻¹ • (x-z))) :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const 2).inv).smul
      (continuous_const.sub continuous_id).measurable
  have hm' : Measurable (fun z : PlaneCoord => ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable.comp hm
  have hmaj : ∀ w, ‖w‖⁻¹ ≤ majorant w := fun w => by unfold majorant; linarith [sq_nonneg ‖w‖]
  constructor
  · refine hB.mono' (hm'.mul hh.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_ne_point x] with z hz
    rw [norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left ((kernel_norm_le x z hz i).trans (hmaj _)) (norm_nonneg _)).trans (hdom z)
  · refine tendsto_integral_of_dominated_convergence B (fun n => ?_) hB (fun n => ?_) ?_
    · have hcont : Continuous (kernelReg x (eps n) i) := by
        unfold kernelReg
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp (continuous_const.sub continuous_id)).div
          (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const) (fun z => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)))
      exact (hcont.mul hh).aestronglyMeasurable
    · filter_upwards [ae_ne_point x] with z hz
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left ((kernelReg_norm_le x z hz n i).trans (hmaj _)) (norm_nonneg _)).trans (hdom z)
    · filter_upwards [ae_ne_point x] with z hz
      exact (kernelReg_lim x z hz i).mul tendsto_const_nhds

private theorem plane_decomp (w : PlaneCoord) : w = ∑ i : Fin 2, w i • planeDir i := by
  ext j
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]

private theorem clm_decomp (L : PlaneCoord →L[ℝ] ℝ) (w : PlaneCoord) :
    L w = ∑ i : Fin 2, w i * L (planeDir i) := by
  conv_lhs => rw [plane_decomp w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, smul_eq_mul]

private theorem ibp_component (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (x : PlaneCoord) (i : Fin 2) :
    Integrable (fun z => Real.log ‖x-z‖ * fderiv ℝ (fderiv ℝ g) z (planeDir i) (planeDir i)) volume ∧
    Integrable (fun z => ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * fderiv ℝ g z (planeDir i)) volume ∧
    (∫ z, Real.log ‖x-z‖ * fderiv ℝ (fderiv ℝ g) z (planeDir i) (planeDir i)) =
    ∫ z, ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * fderiv ℝ g z (planeDir i) := by
  let v := planeDir i
  let h : PlaneCoord → ℝ := fun z => fderiv ℝ g z v
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hg1.clm_apply contDiff_const
  have hhc : HasCompactSupport h := hgc.fderiv_apply ℝ v
  have hh2 : Continuous (fun z => fderiv ℝ h z v) :=
    (hh1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hh2c : HasCompactSupport (fun z => fderiv ℝ h z v) := hhc.fderiv_apply ℝ v
  have hder : ∀ z, fderiv ℝ h z v = fderiv ℝ (fderiv ℝ g) z v v := by
    intro z
    have h₁ := ((hg1.differentiable le_rfl z).hasFDerivAt.clm_apply
      (hasFDerivAt_const v z)).fderiv
    rw [show fderiv ℝ h z = _ from h₁]
    simp
  obtain ⟨hL, hLL⟩ := log_mul_lim (fun z => fderiv ℝ h z v) hh2 hh2c x
  obtain ⟨hK, hKL⟩ := kernel_mul_lim h hh1.continuous hhc x i
  have heq : ∀ n, (∫ z, logReg x (eps n) z * fderiv ℝ h z v) =
      ∫ z, kernelReg x (eps n) i z * h z := by
    intro n
    have hD : Differentiable ℝ (logReg x (eps n)) :=
      fun z => (logReg_deriv x (eps_pos n) z).differentiableAt
    have hCD := logReg_cont x (eps_pos n)
    have hKcont : Continuous (fun z => fderiv ℝ (logReg x (eps n)) z v) := by
      simp only [v, logReg_deriv_apply x (eps_pos n)]
      unfold kernelReg
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp (continuous_const.sub continuous_id)).div
          (((continuous_const.sub continuous_id).norm.pow 2).add continuous_const)
          (fun z => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (eps_pos n)))).neg
    have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := logReg x (eps n)) (g := h) (v := v)
      ((hKcont.mul hh1.continuous).integrable_of_hasCompactSupport hhc.mul_left)
      ((hCD.mul hh2).integrable_of_hasCompactSupport hh2c.mul_left)
      ((hCD.mul hh1.continuous).integrable_of_hasCompactSupport hhc.mul_left)
      hD (hh1.differentiable le_rfl)
    simpa only [v, logReg_deriv_apply x (eps_pos n), neg_mul, integral_neg, neg_neg] using hIBP
  have heqL : (∫ z, Real.log ‖x-z‖ * fderiv ℝ h z v) =
      ∫ z, ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * h z := by
    exact tendsto_nhds_unique hLL (hKL.congr' (Eventually.of_forall fun n => (heq n).symm))
  simpa only [h, v, hder] using And.intro hL (And.intro hK heqL)

theorem logGreenRepresentation :
    ∀ g : PlaneCoord → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → ∀ x : PlaneCoord,
    Integrable (fun z => Real.log ‖x - z‖ * planeLaplacian g z) volume ∧
    g x = (1 / (2 * Real.pi)) * ∫ z, Real.log ‖x - z‖ * planeLaplacian g z ∂volume := by
  intro g hg hgc x
  have H := fun i => ibp_component g hg hgc x i
  have hL : Integrable (fun z => Real.log ‖x-z‖ * planeLaplacian g z) volume := by
    simpa only [planeLaplacian, Finset.mul_sum] using integrable_finset_sum Finset.univ
      (fun i _ => (H i).1)
  refine ⟨hL, ?_⟩
  have hsum : (∫ z, Real.log ‖x-z‖ * planeLaplacian g z) =
      ∫ z, fderiv ℝ g z ((‖x-z‖ ^ 2)⁻¹ • (x-z)) := by
    simp only [planeLaplacian, Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => (H i).1)]
    have hfun : (fun z => fderiv ℝ g z ((‖x-z‖ ^ 2)⁻¹ • (x-z))) = fun z => ∑ i : Fin 2, ((‖x-z‖ ^ 2)⁻¹ • (x-z)) i * fderiv ℝ g z (planeDir i) := by
      funext z; exact clm_decomp _ _
    rw [hfun]
    rw [integral_finset_sum _ (fun i _ => (H i).2.1)]
    exact Finset.sum_congr rfl (fun i _ => (H i).2.2)
  rw [hsum]
  exact rieszRepresentation g (hg.of_le (by norm_num)) hgc x
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
