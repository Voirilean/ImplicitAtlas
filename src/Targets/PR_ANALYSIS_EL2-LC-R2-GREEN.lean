import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Green

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

theorem verify_PR_ANALYSIS_EL2_LC_R2_GREEN : ∀ g : PlaneCoord → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → ∀ x : PlaneCoord,
    Integrable (fun z => Real.log ‖x - z‖ * planeLaplacian g z) volume ∧
    g x = (1 / (2 * Real.pi)) * ∫ z, Real.log ‖x - z‖ * planeLaplacian g z ∂volume :=
  logGreenRepresentation
