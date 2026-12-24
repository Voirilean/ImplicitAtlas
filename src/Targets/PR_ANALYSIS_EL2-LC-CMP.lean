import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact
open ImplicitAtlas.Full.EL
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-CMP** · Arzelà–Ascoli 对角论证（≤ ℓ 阶导数有界 + 一致 Hölder ⇒ 子列在 V 上一致收敛，极限 C^ℓ）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_Compact : ∀ V : Set PlaneCoord, ∀ ℓ : ℕ, CompactLimit V ℓ :=
  compactLimit
