import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Estimate.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- **PR_ANALYSIS_EL2-ELL-LOC-EST** · Pardon C.4 / B.5.8: interior estimate. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_EST :
    ImplicitAtlas.Full.EL.ChartInteriorEstimate :=
  chartInteriorEstimate
