import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

theorem verify_PR_ANALYSIS_EL2_DET_TRANS : ChartAnalysis → ∀ g : CompactAnalysis, ∃ h : PathLifting, TransportLaws h g :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport.transportAnalysis
