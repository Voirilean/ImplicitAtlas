import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_CORR :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F),
      F.SmoothSymbols C.corrected ∧ F.ChangesCoordinates C.corrected :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_smooth_changes
