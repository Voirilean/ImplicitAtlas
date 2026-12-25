import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Defect.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- **PR_ANALYSIS_EL2-ELL-LOC-DEF** · Pardon B.5.9: defect bound and W^(1, 1) vanishing. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_DEF :
    ImplicitAtlas.Full.EL.ChartDefectEstimate ∧ ImplicitAtlas.Full.EL.ChartDefectVanishing :=
  chartDefectAnalysis
