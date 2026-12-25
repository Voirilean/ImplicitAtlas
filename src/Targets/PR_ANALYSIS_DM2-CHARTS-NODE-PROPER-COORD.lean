import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_proper_coord : ∀ (g n : ℕ) (F : CurveFamilyData g n) (p : F.T),
    p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
    ∃ (O : Set F.T) (V : Set F.B) (X Y : F.T → ℂ) (τ : F.B → ℂ) (δ : ℝ),
      IsOpen O ∧ IsOpen V ∧ p ∈ O ∧ 0 < δ ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω τ V ∧
      X p = 0 ∧ Y p = 0 ∧
      (∀ z ∈ O, F.F.proj z ∈ V ∧ ‖X z‖ < δ ∧ ‖Y z‖ < δ ∧ X z * Y z = τ (F.F.proj z)) ∧
      (∀ z ∈ O, ∀ z' ∈ O, F.F.proj z = F.F.proj z' → X z = X z' → Y z = Y z' → z = z') ∧
      (∀ z ∈ O, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔ X z = 0 ∧ Y z = 0)) ∧
      (∀ a ∈ V, ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → x * y = τ a →
        ∃ z ∈ O, F.F.proj z = a ∧ X z = x ∧ Y z = y) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart.exists_node_coordinates
