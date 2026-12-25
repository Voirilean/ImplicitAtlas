import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter

open Set Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.LinearParameter

/-- Pardon, arXiv:1309.2370v6, (B.1.7)–(B.1.8), l. 6297–6311: linear in the first variable,
`C^l` in the second, bounds uniform in the first variable ⟹ jointly `C^l`. -/
theorem verify_PR_ANALYSIS_EL2_SM_LIN :
    ∀ {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
      ∀ (U : Set E₂), IsOpen U → ∀ (l : ℕ) (g : E₁ × E₂ → G),
        (∀ y ∈ U, ∀ ξ η : E₁, g (ξ + η, y) = g (ξ, y) + g (η, y)) →
        (∀ y ∈ U, ∀ (c : ℝ) (ξ : E₁), g (c • ξ, y) = c • g (ξ, y)) →
        (∀ ξ : E₁, ContDiffOn ℝ l (fun y => g (ξ, y)) U) →
        (∀ y₀ ∈ U, ∃ ε > 0, ∃ C > 0, closedBall y₀ ε ⊆ U ∧
          ∀ ξ : E₁, ∀ j ≤ l, ∀ y ∈ closedBall y₀ ε,
            ‖iteratedFDeriv ℝ j (fun y => g (ξ, y)) y‖ ≤ C * ‖ξ‖) →
        ContDiffOn ℝ l g (Set.univ ×ˢ U) :=
  fun U hU l g => contDiffOn_of_linear_first U hU l g
