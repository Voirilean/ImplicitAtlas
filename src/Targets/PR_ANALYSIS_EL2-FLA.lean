import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

/-- **PR_ANALYSIS_EL2-FLA** · Pardon C.13.4 / C.1.6 / C.4.1 · FloerEndAnalysis + FloerMapAnalysis（周期标架、谱隙权、管、拓扑、坐标）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_FloerEndMap : (ImplicitAtlas.Full.EL.FloerEndAnalysis ∧ ImplicitAtlas.Full.EL.FloerMapAnalysis) :=
  floerEndMapAnalysis
