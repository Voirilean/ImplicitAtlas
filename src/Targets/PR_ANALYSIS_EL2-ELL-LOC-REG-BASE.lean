import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-BASE** · Pardon B.5.2 (B.5.8): base case `k = 1`. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_BASE {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    (U : Set PlaneCoord) (hU : IsOpen U) (hD : D.SmoothEllipticOn U) (u η : PlaneCoord → ι → ℝ)
    (heq : D.WeakEquation U u η) (hu : IsChartSobolevLocVec U 0 2 u ∨ ContinuousOn u U)
    (hη : IsChartSobolevLocVec U 0 2 η) : IsChartSobolevLocVec U 1 2 u :=
  chartInteriorRegularityOne D U hU hD u η heq hu hη
