import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.ThickCover.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_rigid_thick : ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (K : Set F.T), IsCompact K →
    (∀ z ∈ K, F.F.proj z = b ∧ z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∃ (U : Set F.B) (O : Set F.T) (m : ℕ)
      (chart : Fin m → PartialHomeomorph F.T (BaseModel g n × ℂ)),
      IsOpen U ∧ b ∈ U ∧ U ⊆ (chartAt (BaseModel g n) b).source ∧ IsOpen O ∧ K ⊆ O ∧
      (∀ i, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart i)
        (chart i).source) ∧
      (∀ i, ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm
        (chart i).target) ∧
      (∀ i, ∀ x ∈ (chart i).source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
        (chart i x).1 = chartAt (BaseModel g n) b (F.F.proj x)) ∧
      (∀ i, ∀ a ∈ U, ∀ w ∈ ball (0 : ℂ) 3,
        (chartAt (BaseModel g n) b a, w) ∈ (chart i).target) ∧
      (∀ x ∈ O, F.F.proj x ∈ U → ∃ i, x ∈ (chart i).source ∧ ‖(chart i x).2‖ < 1) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.ThickCover.exists_thick_product_cover
