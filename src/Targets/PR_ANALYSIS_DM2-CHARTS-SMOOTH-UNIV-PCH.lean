import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_smooth_univ_pch :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → ∀ x : F.T, F.F.proj x = b →
    ∃ (r : ℝ) (V : Set F.B) (W : Set F.T) (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T),
      0 < r ∧ IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
        ψ z s ∈ W ∧ F.F.proj (ψ z s) = s ∧ φ (ψ z s) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) ∧
      φ x = 0 ∧
      (∀ i, F.F.mark i b = x → ∀ s ∈ V, ψ 0 s = F.F.mark i s) ∧
      (∀ i, F.F.mark i b ≠ x → ∀ s ∈ V, F.F.mark i s ∉ W) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.exists_product_chart
