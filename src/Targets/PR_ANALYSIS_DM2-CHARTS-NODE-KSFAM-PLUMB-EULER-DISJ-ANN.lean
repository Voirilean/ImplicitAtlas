import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Ann.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Ann

noncomputable section
open scoped Manifold ContDiff Topology

/-- **PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ-ANN** · 单个环域的同调秩（Hatcher, Algebraic Topology §2.2；Pardon 附录 plumbing）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_DISJ_ANN : ∀ (a b : ℝ), 0 < a → a < b →
    (FiniteDimensional ℚ (VFC.HQ 0 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 0 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 0) :=
  annulus_ranks