import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- **PR_ANALYSIS_EL2-ELL-LOC** · formal target of the sub-card (Pardon, arXiv:1309.2370v6, B.5.2, C.4, C.5). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC :
    ImplicitAtlas.Full.EL.LocalEllipticAnalysis :=
  localEllipticAnalysis
