import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- **PR_ANALYSIS_EL2-ELL-LOC-ASM** · Pardon B.5.2: assembled `LocalEllipticAnalysis`. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_ASM :
    ImplicitAtlas.Full.EL.LocalEllipticAnalysis :=
  localEllipticAnalysis
