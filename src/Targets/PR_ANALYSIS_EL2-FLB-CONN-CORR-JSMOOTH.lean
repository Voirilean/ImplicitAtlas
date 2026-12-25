import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_CORR_JSMOOTH :
    ∀ (F : FloerCylinderInput) (a : F.target.M),
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2)
      (Set.univ ×ˢ (F.localChart a).target) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_complex_joint_smooth
