import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.NeckBound

/-!
# Bounds and limits across the neck `x * y = t`

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit

theorem verify_ksfam_open_limit_neckbound :
    (∀ (r ρ M T : ℝ), 0 < r → 0 < ρ → ρ < r → ∀ (t τ : ℕ → ℂ) (α β : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (α k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (β k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖α k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖β k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → t k ≠ 0 → α k x * (t k / x) + x * β k (t k / x) = τ k) →
      (∀ k, ‖τ k‖ ≤ T) →
      (∀ k, t k = 0 → DifferentiableOn ℂ (α k) (ball 0 r) ∧ DifferentiableOn ℂ (β k) (ball 0 r)) →
      ∃ M' : ℝ, ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖α k x‖ ≤ M' ∧ ‖β k x‖ ≤ M') ∧
    (∀ (r ρ M T : ℝ), 0 < r → 0 < ρ → ρ < r → ∀ (t τ : ℕ → ℂ) (τ₀ : ℂ),
      Tendsto t atTop (𝓝 0) → Tendsto τ atTop (𝓝 τ₀) → ∀ (α β : ℕ → ℂ → ℂ),
      (∀ k, DifferentiableOn ℂ (α k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k, DifferentiableOn ℂ (β k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r}) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖α k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ρ ≤ ‖x‖ → ‖β k x‖ ≤ M) →
      (∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → t k ≠ 0 → α k x * (t k / x) + x * β k (t k / x) = τ k) →
      (∀ k, ‖τ k‖ ≤ T) →
      (∀ k, t k = 0 → DifferentiableOn ℂ (α k) (ball 0 r) ∧ α k 0 = 0 ∧
        DifferentiableOn ℂ (β k) (ball 0 r) ∧ β k 0 = 0 ∧ τ k = 0) →
      τ₀ = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℂ → ℂ,
        DifferentiableOn ℂ A (ball 0 r) ∧ DifferentiableOn ℂ B (ball 0 r) ∧ A 0 = 0 ∧ B 0 = 0 ∧
        TendstoLocallyUniformlyOn (fun k => α (φ k)) A atTop (ball 0 r \ {0}) ∧
        TendstoLocallyUniformlyOn (fun k => β (φ k)) B atTop (ball 0 r \ {0})) :=
  ⟨neck_inner_bound, neck_limit⟩
