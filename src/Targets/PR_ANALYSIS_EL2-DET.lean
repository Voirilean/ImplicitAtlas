import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

/-- **PR_ANALYSIS_EL2-DET** · Pardon C.13.3 / C.13.19–22 · DeterminantFamilyAnalysis（行列式线族的区间、修正、chart 与搬运律）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_DeterminantFamily : ImplicitAtlas.Full.EL.DeterminantFamilyAnalysis :=
  determinantFamilyAnalysis
