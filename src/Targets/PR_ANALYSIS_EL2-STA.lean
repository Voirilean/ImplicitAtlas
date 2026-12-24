import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization

/-- **PR_ANALYSIS_EL2-STA** · Pardon B.13 / C.13.21 · StabilizationAnalysis（稳定化 chart，纯有限维线性代数）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_Stabilization : ImplicitAtlas.Full.EL.StabilizationAnalysis :=
  stabilizationAnalysis
