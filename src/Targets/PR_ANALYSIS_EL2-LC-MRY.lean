import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey
open ImplicitAtlas.Full.EL
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-MRY** · Pardon (B.1.7) · 光滑函数的 Morrey/Hölder 内部估计（(k-ℓ)p > 2，W^{k,p} ↪ C^{ℓ,α}）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_Morrey : ∀ W V : Set PlaneCoord, IsOpen W → IsOpen V → IsChartRelCompact V W → ∀ k ℓ : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p → ChartSobolevPointwiseCondition k ℓ p → SmoothHolderEstimate W V k ℓ p :=
  smoothHolderEstimate
