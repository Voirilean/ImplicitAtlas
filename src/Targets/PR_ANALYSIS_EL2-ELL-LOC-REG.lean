import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG** · Pardon B.5.2 (B.5.8) / C.4: interior regularity. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG :
    ImplicitAtlas.Full.EL.ChartInteriorRegularity :=
  chartInteriorRegularity
