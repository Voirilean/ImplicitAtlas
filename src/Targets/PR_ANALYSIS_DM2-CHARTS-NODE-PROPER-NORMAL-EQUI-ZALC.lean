import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_PROPER_NORMAL_EQUI_ZALC :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (f : ℕ → ℂ → M) (K : Set M), IsCompact K →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f k) (ball (0 : ℂ) 4)) →
    (∀ k, ∀ w ∈ ball (0 : ℂ) 4, f k w ∈ K) →
    ∀ (x y : ℕ → ℂ) (z z' : M), (∀ k, ‖x k‖ ≤ 2) → Tendsto (fun k => y k - x k) atTop (𝓝 0) →
      z ≠ z' → Tendsto (fun k => f k (x k)) atTop (𝓝 z) →
      Tendsto (fun k => f k (y k)) atTop (𝓝 z') →
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℂ) (w₀ : ℂ) (ρ : ℕ → ℝ) (h : ℂ → M),
      StrictMono φ ∧ ‖w₀‖ ≤ 2 ∧ Tendsto w atTop (𝓝 w₀) ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h ∧ (∃ ζ₁ ζ₂, h ζ₁ ≠ h ζ₂) ∧
      ∀ (ζ : ℂ) (ζs : ℕ → ℂ), Tendsto ζs atTop (𝓝 ζ) →
        Tendsto (fun k => f (φ k) (w k + (ρ k : ℂ) * ζs k)) atTop (𝓝 (h ζ)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Zalcman.zalcman_reparametrization
