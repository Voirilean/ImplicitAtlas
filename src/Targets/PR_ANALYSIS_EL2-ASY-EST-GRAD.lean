import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Gradient.Basic

open MeasureTheory ImplicitAtlas.Full.EL
open scoped ContDiff

theorem verify_PR_ANALYSIS_EL2_ASY_EST_GRAD :
  ∀ n : ℕ, ∀ B₀ : ℝ, 0 < B₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∃ K : ℝ, 0 < K ∧
    ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n) (c : BallModel n),
      IsUnitBallStructure j →
      (∀ m ≤ 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B₀) →
      (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ w x) →
      Set.MapsTo w (Metric.closedBall localCentre r) (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball localCentre r,
        fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0) →
      (∀ x ∈ Metric.ball localCentre r, ‖w x - c‖ ≤ δ) →
      ∀ x ∈ Metric.ball localCentre (r/2), ‖fderiv ℝ w x‖ ≤ K :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.gradientBound
