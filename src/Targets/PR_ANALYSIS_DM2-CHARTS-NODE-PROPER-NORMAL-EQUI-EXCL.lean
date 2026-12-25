import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_PROPER_NORMAL_EQUI_EXCL :
  ∀ (g n : ℕ) (A : StableMarked g n) (h : ℂ → A.val.curve.N),
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h → Function.Injective h →
    (∀ z, h z ∉ A.val.curve.branchPoints) →
    {z : ℂ | ∃ i, A.val.curve.ν (h z) = A.val.mark i}.Subsingleton → False :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion.no_injective_entire_curve
