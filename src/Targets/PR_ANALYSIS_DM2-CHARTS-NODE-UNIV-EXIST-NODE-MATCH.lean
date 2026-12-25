import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Matching.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
theorem verify_pr_analysis_dm2_charts_node_univ_exist_node_match :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ x : (F.obj b).val.curve.C, x ∈ (F.obj b).val.curve.nodes →
    ∀ (W : Set F.T) (W' : Set Q.T), IsOpen W → IsOpen W' →
      (F.realise b x).val ∈ W → (Q.realise c (e.hom x)).val ∈ W' →
    ∃ D : MatchedNodeChart F b Q c e x, D.left.O ⊆ W ∧ D.right.O ⊆ W' :=
  exists_matched_local_node

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
