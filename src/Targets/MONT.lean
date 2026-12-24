import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc.Basic

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter

theorem verify_pr_analysis_dm2_asm_isomprop_mont :
    ∀ (x₀ : ℂ) (R M : ℝ), 0 < R → 0 ≤ M → ∀ f : ℕ → ℂ → ℂ,
      (∀ k, DifferentiableOn ℂ (f k) (ball x₀ R)) →
      (∀ k, ∀ z ∈ ball x₀ R, ‖f k z‖ ≤ M) →
      ∃ (φ : ℕ → ℕ) (A : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ A (ball x₀ R) ∧
        TendstoLocallyUniformlyOn (fun k => f (φ k)) A atTop (ball x₀ R) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc.montel_ball
