import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Bootstrap.Basic

open MeasureTheory ImplicitAtlas.Full.EL
open scoped ContDiff

theorem verify_PR_ANALYSIS_EL2_ASY_EST_BOOT :
  ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ k : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n),
      IsUnitBallStructure j →
      (∀ m ≤ k + 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) →
      (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ w x) →
      Set.MapsTo w (Metric.closedBall localCentre r) (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball localCentre r,
        fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0) →
      (∀ x ∈ Metric.ball localCentre r, ‖fderiv ℝ w x‖ ≤ B) →
      ∀ m ≤ k, ∀ x ∈ Metric.ball localCentre (r/2), ‖iteratedFDeriv ℝ m w x‖ ≤ C :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.bootstrap
