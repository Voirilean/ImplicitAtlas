import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.UnitKernel

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

theorem verify_PR_ANALYSIS_EL2_LC_R2_UNIT : ∀ q : ℝ≥0∞, 2 < q → q < ∞ → ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord, ‖u‖ = 1 →
    Memℒp (logDifference u 0) q volume ∧ (eLpNorm (logDifference u 0) q volume).toReal ≤ C :=
  logDifferenceUnitBound
