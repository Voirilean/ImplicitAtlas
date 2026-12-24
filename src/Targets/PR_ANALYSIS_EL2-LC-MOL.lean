import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
open ImplicitAtlas.Full.EL
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-MOL** · Pardon (B.1.7) 步骤 1 · 磨光逼近子（光滑、字导数 = 弱导数的磨光、L^p 与 jet 范数受控）（Pardon, arXiv:1309.2370v6）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_Mollified : ∀ U W : Set PlaneCoord, IsOpen U → IsOpen W → IsChartRelCompact W U → ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p → ∀ f : PlaneCoord → ℝ, ∀ G : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet U k p f G → MollifiedApproximants U W k p f G :=
  mollifiedApproximants
