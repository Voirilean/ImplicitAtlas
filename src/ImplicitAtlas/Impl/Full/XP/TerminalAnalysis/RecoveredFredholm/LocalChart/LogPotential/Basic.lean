import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Green
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Scale

/-!
# Two-point estimate from the logarithmic potential (second order Morrey)

Pardon (B.1.7); Evans §5.6.3.  Subtracting the logarithmic Green representation at `x` and `y`
gives `g x - g y = (2π)⁻¹ ∫ (log ‖x - z‖ - log ‖y - z‖) Δg(z)`.  Hölder's inequality with the
conjugate exponent `q = p / (p - 1) > 2`, the scaling bound for the log difference in `L^q` and
`|Δg| ≤ 2 ‖D²g‖` give the estimate with exponent `2 - 2 / p`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential

open ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

/-- The two-point estimate `‖g x - g y‖ ≤ C ‖x - y‖^α ‖D²g‖_{L^p}` for compactly supported `C²`
functions on the plane, at distances at most one. -/
def LogPotentialAnalysis : Prop :=
  ∀ (p : ℝ≥0∞), IsSobolevExponent p → p < 2 → ∀ α : ℝ, 0 < α → α ≤ 2 - 2 / p.toReal →
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      ∀ x y : PlaneCoord, ‖x - y‖ ≤ 1 →
        ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α *
          (eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) p volume).toReal

private theorem norm_planeDir' (i : Fin 2) : ‖planeDir i‖ = 1 := by
  simp [planeDir]

private theorem norm_planeLaplacian_le (g : PlaneCoord → ℝ) (z : PlaneCoord) :
    ‖planeLaplacian g z‖ ≤ 2 * ‖fderiv ℝ (fderiv ℝ g) z‖ := by
  have h : ∀ i : Fin 2,
      ‖fderiv ℝ (fderiv ℝ g) z (planeDir i) (planeDir i)‖ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ := by
    intro i
    have := (fderiv ℝ (fderiv ℝ g) z).le_opNorm₂ (planeDir i) (planeDir i)
    simpa [norm_planeDir'] using this
  unfold planeLaplacian
  refine (norm_sum_le _ _).trans ?_
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (h 0) (h 1)

theorem logPotentialTwoPoint (p : ℝ≥0∞) (hp : IsSobolevExponent p) (hp2 : p < 2) (α : ℝ)
    (_hα0 : 0 < α) (hα : α ≤ 2 - 2 / p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      ∀ x y : PlaneCoord, ‖x - y‖ ≤ 1 →
        ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α *
          (eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) p volume).toReal := by
  obtain ⟨hp1, hptop⟩ := hp
  set pr : ℝ := p.toReal with hpr
  have hpr1 : 1 < pr := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
    simpa using this
  have hpr2 : pr < 2 := by
    have := (ENNReal.toReal_lt_toReal hptop.ne ENNReal.ofNat_ne_top).mpr hp2
    simpa using this
  set qr : ℝ := pr / (pr - 1) with hqr
  have hpr0 : 0 < pr := by linarith
  have hsub : 0 < pr - 1 := by linarith
  have hqr2 : 2 < qr := by
    rw [hqr, lt_div_iff₀ hsub]
    linarith
  have hqr0 : 0 < qr := by linarith
  have hconj : qr.IsConjExponent pr := by
    refine ⟨by linarith, ?_⟩
    rw [hqr, inv_div]
    field_simp
  set q : ℝ≥0∞ := ENNReal.ofReal qr with hq
  have hq2 : 2 < q := by
    rw [hq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff hqr0).mpr hqr2
  have hqtop : q < ∞ := ENNReal.ofReal_lt_top
  have hqreal : q.toReal = qr := ENNReal.toReal_ofReal hqr0.le
  have hexp : 2 / q.toReal = 2 - 2 / pr := by
    rw [hqreal, hqr]
    field_simp
    ring
  have hpof : ENNReal.ofReal pr = p := ENNReal.ofReal_toReal hptop.ne
  obtain ⟨C', hC', hlog⟩ := logDifferenceBound q hq2 hqtop
  refine ⟨C' / Real.pi, div_pos hC' Real.pi_pos, ?_⟩
  intro g hg hsupp x y hxy
  set H : PlaneCoord → ℝ := fun z => ‖fderiv ℝ (fderiv ℝ g) z‖ with hH
  have hHcont : Continuous H := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
    exact (h1.continuous_fderiv le_rfl).norm
  have hHsupp : HasCompactSupport H := ((hsupp.fderiv ℝ).fderiv ℝ).norm
  have hHmem : Memℒp H p volume := hHcont.memℒp_of_hasCompactSupport hHsupp
  obtain ⟨hix, hgx⟩ := logGreenRepresentation g hg hsupp x
  obtain ⟨hiy, hgy⟩ := logGreenRepresentation g hg hsupp y
  obtain ⟨hLmem, hLnorm⟩ := hlog x y
  have hdiff : g x - g y =
      (1 / (2 * Real.pi)) * ∫ z, logDifference x y z * planeLaplacian g z ∂volume := by
    rw [hgx, hgy, ← mul_sub, ← integral_sub hix hiy]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [logDifference]
    ring
  have hHolder := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure PlaneCoord))
    (f := logDifference x y) (g := H) hconj (by rw [← hq]; exact hLmem)
    (by rw [hpof]; exact hHmem)
  have hnormL : (∫ z, ‖logDifference x y z‖ ^ qr ∂volume) ^ (1 / qr) =
      (eLpNorm (logDifference x y) q volume).toReal := by
    have hq0 : q ≠ 0 := (lt_trans (by norm_num) hq2).ne'
    rw [hLmem.eLpNorm_eq_integral_rpow_norm hq0 hqtop.ne, hqreal, one_div,
      ENNReal.toReal_ofReal]
    exact Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) _
  have hnormH : (∫ z, ‖H z‖ ^ pr ∂volume) ^ (1 / pr) = (eLpNorm H p volume).toReal := by
    have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
    rw [hHmem.eLpNorm_eq_integral_rpow_norm hp0 hptop.ne, ← hpr, one_div,
      ENNReal.toReal_ofReal]
    exact Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) _
  rw [hnormL, hnormH] at hHolder
  have hint : Integrable (fun z => ‖logDifference x y z‖ * ‖H z‖) volume := by
    have hix2 : Integrable (fun z => logDifference x y z * H z) volume := by
      have hq1 : (1 : ℝ≥0∞) ≤ q := (lt_trans (by norm_num) hq2).le
      refine ((hLmem.locallyIntegrable hq1).integrable_smul_left_of_hasCompactSupport
        hHcont hHsupp).congr (Filter.Eventually.of_forall fun z => ?_)
      simp [mul_comm]
    simpa [norm_mul] using hix2.norm
  have hbound : ‖∫ z, logDifference x y z * planeLaplacian g z ∂volume‖ ≤
      2 * ((eLpNorm (logDifference x y) q volume).toReal * (eLpNorm H p volume).toReal) := by
    refine (norm_integral_le_of_norm_le (hint.const_mul 2)
      (Filter.Eventually.of_forall fun z => ?_)).trans ?_
    · rw [norm_mul]
      have h1 := norm_planeLaplacian_le g z
      have h2 : ‖H z‖ = ‖fderiv ℝ (fderiv ℝ g) z‖ :=
        Real.norm_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ g) z))
      rw [h2]
      nlinarith [norm_nonneg (logDifference x y z), h1]
    · rw [integral_mul_left]
      exact mul_le_mul_of_nonneg_left hHolder (by norm_num)
  have hHnn : 0 ≤ (eLpNorm H p volume).toReal := ENNReal.toReal_nonneg
  have hmain : ‖g x - g y‖ ≤
      (C' / Real.pi) * ‖x - y‖ ^ (2 - 2 / pr) * (eLpNorm H p volume).toReal := by
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    rw [hexp] at hLnorm
    calc 1 / (2 * Real.pi) * ‖∫ z, logDifference x y z * planeLaplacian g z ∂volume‖
        ≤ 1 / (2 * Real.pi) * (2 * ((C' * ‖x - y‖ ^ (2 - 2 / pr)) *
            (eLpNorm H p volume).toReal)) := by
          refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLnorm hHnn) (by norm_num)
      _ = (C' / Real.pi) * ‖x - y‖ ^ (2 - 2 / pr) * (eLpNorm H p volume).toReal := by
          ring
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | h0
  · have hxy0 : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [hxy0, sub_self, norm_zero]
    have : 0 ≤ C' / Real.pi := (div_pos hC' Real.pi_pos).le
    positivity
  · refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hHnn)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 hxy hα)
      (div_pos hC' Real.pi_pos).le

theorem logPotentialAnalysis : LogPotentialAnalysis :=
  fun p hp hp2 α hα0 hα => logPotentialTwoPoint p hp hp2 α hα0 hα

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
