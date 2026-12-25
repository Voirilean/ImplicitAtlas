import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-BOOT** · Pardon C.11.2: bootstrap step `k ≥ 2`. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_BOOT {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    (U : Set PlaneCoord) (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ v θ : PlaneCoord → ι → ℝ, D.WeakEquation U v θ →
      (IsChartSobolevLocVec U 0 2 v ∨ ContinuousOn v U) →
      IsChartSobolevLocVec U (k - 1 - 1) 2 θ → IsChartSobolevLocVec U (k - 1) 2 v)
    (u η : PlaneCoord → ι → ℝ) (heq : D.WeakEquation U u η)
    (hu : IsChartSobolevLocVec U 0 2 u ∨ ContinuousOn u U)
    (hη : IsChartSobolevLocVec U (k - 1) 2 η) : IsChartSobolevLocVec U k 2 u :=
  bootstrapStep D U hU hD hk ih u η heq hu hη
