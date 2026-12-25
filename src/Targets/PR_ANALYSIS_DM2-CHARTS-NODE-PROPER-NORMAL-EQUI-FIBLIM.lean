import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_PROPER_NORMAL_EQUI_FIBLIM :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (c : ℕ → F.B), Tendsto c atTop (𝓝 b) →
    ∀ (f : ℕ → ℂ → F.T),
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (f k) (ball (0 : ℂ) 4)) →
    (∀ k, InjOn (f k) (ball (0 : ℂ) 4)) →
    (∀ k, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (f k w) = c k ∧
      f k w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∀ (w : ℕ → ℂ) (w₀ : ℂ) (ρ : ℕ → ℝ) (h : ℂ → F.T), ‖w₀‖ ≤ 2 → Tendsto w atTop (𝓝 w₀) →
      (∀ k, 0 < ρ k) → Tendsto ρ atTop (𝓝 0) → ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω h →
      (∃ ζ₁ ζ₂, h ζ₁ ≠ h ζ₂) →
      (∀ (ζ : ℂ) (ζs : ℕ → ℂ), Tendsto ζs atTop (𝓝 ζ) →
        Tendsto (fun k => f k (w k + (ρ k : ℂ) * ζs k)) atTop (𝓝 (h ζ))) →
    (∀ ζ, F.F.proj (h ζ) = b ∧ h ζ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) ∧
      Function.Injective h ∧
      (∀ (ζ : ℂ) (i : Fin n), h ζ = F.F.mark i b → ∃ ζs : ℕ → ℂ, Tendsto ζs atTop (𝓝 ζ) ∧
        ∀ᶠ k in atTop, f k (w k + (ρ k : ℂ) * ζs k) = F.F.mark i (c k)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.FibreLimit.fibre_disk_limit
