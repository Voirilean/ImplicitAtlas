import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
open ImplicitAtlas.Full.EL
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-AE** · Pardon (B.1.7)/(B.1.8)/(C.1.10) · a.e. 代表存在：W^{k,p}(U) ↪ C^ℓ(U)（ChartRepresentativeEmbedding）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_Representative : ImplicitAtlas.Full.EL.ChartRepresentativeEmbedding :=
  representativeEmbedding
