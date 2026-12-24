import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

theorem verify_PR_ANALYSIS_EL2_LC_R2_ASM : ∀ (p : ℝ≥0∞), IsSobolevExponent p → p < 2 → ∀ α : ℝ, 0 < α → α ≤ 2 - 2 / p.toReal →
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      ∀ x y : PlaneCoord, ‖x - y‖ ≤ 1 →
        ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α *
          (eLpNorm (fun z => ‖fderiv ℝ (fderiv ℝ g) z‖) p volume).toReal :=
  logPotentialAnalysis
