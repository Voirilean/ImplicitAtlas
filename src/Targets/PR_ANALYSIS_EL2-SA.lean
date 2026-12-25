import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas

/-- **PR_ANALYSIS_EL2-SA** · Pardon B.4 / C.4.2 · SectionAtlasAnalysis（图集无关性与搬运范数界）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_SectionAtlas : ImplicitAtlas.Full.EL.SectionAtlasAnalysis :=
  sectionAtlasAnalysis
