import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.ThickAtlas.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_proper_atlas : ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (K : Set F.T), IsCompact K →
    (∀ z ∈ K, F.F.proj z = b ∧ z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∃ (V : Set F.B) (O : Set F.T) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T),
      IsOpen V ∧ b ∈ V ∧ IsOpen O ∧ K ⊆ O ∧
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) ∧
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) ∧
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) ∧
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) ∧
      (∀ z ∈ O, F.F.proj z ∈ V → ∃ j, ∃ w ∈ ball (0 : ℂ) 1, Ψ j w (F.F.proj z) = z) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.ThickAtlas.exists_thick_atlas
