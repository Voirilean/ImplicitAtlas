import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart

/-- **PR_ANALYSIS_EL2-LC** · Pardon B.1 · LocalChartAnalysis（Sobolev 类的 C^ℓ 代表）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LocalChart : ImplicitAtlas.Full.EL.LocalChartAnalysis :=
  localChartAnalysis
