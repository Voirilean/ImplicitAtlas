import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Scale

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

theorem verify_PR_ANALYSIS_EL2_LC_R2_SCALE : ∀ q : ℝ≥0∞, 2 < q → q < ∞ → ∃ C : ℝ, 0 < C ∧ ∀ x y : PlaneCoord,
    Memℒp (logDifference x y) q volume ∧
    (eLpNorm (logDifference x y) q volume).toReal ≤ C * ‖x - y‖ ^ (2 / q.toReal) :=
  logDifferenceBound
