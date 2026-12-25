import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

/-- **PR_ANALYSIS_EL2-SP** · Pardon B.1.7 / C.1.10 · SectionPointAnalysis（有界赋值泛函与标架无关性）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SectionPoint : ImplicitAtlas.Full.EL.SectionPointAnalysis :=
  sectionPointAnalysis
