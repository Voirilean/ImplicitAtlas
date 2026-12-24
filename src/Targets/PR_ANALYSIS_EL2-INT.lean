import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation

/-- **PR_ANALYSIS_EL2-INT** · Pardon B.13 / C.13.21 · IntegralOrientationAnalysis（定向线的和相容性，纯有限维线性代数）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_IntegralOrientation : ImplicitAtlas.Full.EL.IntegralOrientationAnalysis :=
  integralOrientationAnalysis
