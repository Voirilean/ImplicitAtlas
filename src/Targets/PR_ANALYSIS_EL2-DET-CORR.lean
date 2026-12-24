import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

theorem verify_PR_ANALYSIS_EL2_DET_CORR : IntervalAnalysis ∧ CorrectionAnalysis :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.intervalAndCorrection
