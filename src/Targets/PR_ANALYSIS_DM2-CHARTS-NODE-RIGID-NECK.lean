import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NeckQuotient.Basic

noncomputable section
open scoped Topology
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_rigid_neck : ∀ (r C : ℝ), 0 < r → ∀ (t s : ℕ → ℂ) (ε : ℕ → ℝ), (∀ k, t k ≠ 0) →
    Tendsto t atTop (𝓝 0) → (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
    ∀ (X Y : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (X k) {x : ℂ | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (Y k) {x : ℂ | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → X k x * Y k x = s k) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖x‖ → ‖X k x - x‖ ≤ C * ε k) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → r / 2 ≤ ‖t k / x‖ →
        ‖Y k x - t k / x‖ ≤ C * ε k) →
      ∃ C' : ℝ, ∀ᶠ k in atTop, ‖s k - t k‖ ≤ C' * ‖t k‖ * ε k ∧
        ∀ x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r →
          ‖X k x - x‖ ≤ C' * ε k * ‖x‖ ∧ ‖Y k x - t k / x‖ ≤ C' * ε k * ‖t k / x‖ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NeckQuotient.neck_isom_bounds
