import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_CORR_ASM :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F),
      F.SmoothSymbols C.corrected ∧ F.ChangesCoordinates C.corrected :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_smooth_changes
