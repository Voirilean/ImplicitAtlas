import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_smooth_ksfam :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) ∧
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.exists_ksFamily
