import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_proper_nocollapse_core : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∀ f : F.T → F.T,
    (∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → F.F.proj (f p) = b ∧
      ∀ x : ∀ k, (F.obj (a k)).val.curve.C,
        Tendsto (fun k => (F.realise (a k) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c k) ((e k).hom (x k))).val) atTop (𝓝 (f p))) →
    ∀ h : F.T → F.T,
    (∀ q : F.T, F.F.proj q = b → q ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → F.F.proj (h q) = b ∧
      ∀ y : ∀ k, (F.obj (c k)).val.curve.C,
        Tendsto (fun k => (F.realise (c k) (y k)).val) atTop (𝓝 q) →
        Tendsto (fun k => (F.realise (a k) ((e k).hom.symm (y k))).val) atTop (𝓝 (h q))) →
    ∀ p : F.T, F.F.proj p = b → p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → f p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.limit_smooth
