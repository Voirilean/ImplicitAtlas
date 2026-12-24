import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Linear.Basic

open MeasureTheory ImplicitAtlas.Full.EL
open scoped ContDiff

theorem verify_PR_ANALYSIS_EL2_ASY_EST_LIN :
  ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ k : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ (B : PlaneCoord → BallModel n →L[ℝ] BallModel n) (ξ : PlaneCoord → BallModel n),
      (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ B x) →
      (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ ξ x) →
      (∀ x ∈ Metric.ball localCentre r, ∀ v, B x (B x v) = -v) →
      (∀ m ≤ k + 2, ∀ x ∈ Metric.ball localCentre r, ‖iteratedFDeriv ℝ m B x‖ ≤ K) →
      (∀ m ≤ k + 2, ∀ x ∈ Metric.ball localCentre r,
        ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ ξ y (planeDir 0) +
            B y (fderiv ℝ ξ y (planeDir 1))) x‖ ≤
          K * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) →
      ‖iteratedFDeriv ℝ k ξ localCentre‖ ≤
        C * Real.sqrt (∫ x in Metric.ball localCentre r, ‖ξ x‖ ^ 2) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.linearEstimate
