import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Disk.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Disk

noncomputable section
open scoped Manifold ContDiff Topology

/-- **PR_ANALYSIS_DM2-CHARTS-NODE-KSFAM-PLUMB-EULER-DISJ-DISK** · 单个开圆盘的同调秩（Hatcher, Algebraic Topology §2.2；Pardon 附录 plumbing）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_DISJ_DISK : ∀ (r : ℝ), 0 < r →
    (FiniteDimensional ℚ (VFC.HQ 0 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 0 (Metric.ball (0 : ℂ) r)) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 1 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 1 (Metric.ball (0 : ℂ) r)) = 0) ∧
    (FiniteDimensional ℚ (VFC.HQ 2 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 2 (Metric.ball (0 : ℂ) r)) = 0) :=
  disc_ranks