import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.LogPotential
open ImplicitAtlas.Full.EL
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-R2** · log 势两点估计 / 二阶 Morrey（平面，1 < p < 2）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_LogPotential : LogPotentialAnalysis :=
  logPotentialAnalysis
