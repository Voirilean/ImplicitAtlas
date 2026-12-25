import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving

/-- **PR_ANALYSIS_EL2-SM** · Pardon B.1.5/B.1.8/C.1.10 · SectionMovingAnalysis（Sobolev 移动交点芽）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SectionMoving : ImplicitAtlas.Full.EL.SectionMovingAnalysis :=
  sectionMovingAnalysis
