import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_proper_nocollapse_dich : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∀ f : F.T → F.T,
    (∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → F.F.proj (f p) = b ∧
      ∀ x : ∀ k, (F.obj (a k)).val.curve.C,
        Tendsto (fun k => (F.realise (a k) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c k) ((e k).hom (x k))).val) atTop (𝓝 (f p))) →
    ∀ z w : (F.obj b).val.curve.N, w ∈ connectedComponent z →
      (F.realise b ((F.obj b).val.curve.ν z)).val ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      (F.realise b ((F.obj b).val.curve.ν w)).val ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      f (F.realise b ((F.obj b).val.curve.ν z)).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      f (F.realise b ((F.obj b).val.curve.ν w)).val = f (F.realise b ((F.obj b).val.curve.ν z)).val :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Dichotomy.collapse_constant
