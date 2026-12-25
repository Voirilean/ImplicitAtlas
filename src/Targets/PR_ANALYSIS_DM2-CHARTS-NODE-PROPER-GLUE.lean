import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_proper_glue : (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z₀ : F.T, F.F.proj z₀ = b → z₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ y₀ : F.T, F.F.proj y₀ = b ∧ y₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∧
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 z₀) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 y₀)) →
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
      (∀ γ, IsOpen (W γ)) →
      (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
      ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
        ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
            ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.isom_proper_of_limit
