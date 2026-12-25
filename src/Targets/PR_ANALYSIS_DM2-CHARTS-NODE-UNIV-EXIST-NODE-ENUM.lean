import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Enumeration.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
theorem verify_pr_analysis_dm2_charts_node_univ_exist_node_enum :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty →
      ∃ (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
        Function.Injective q ∧
        (∀ j, q j ∈ (F.obj b).val.curve.nodes) ∧
        (∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) ∧
        δ ≤ 3 * g + n - 3 ∧
        (∀ x : (F.obj b).val.curve.C,
          (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
            x ∈ (F.obj b).val.curve.nodes) :=
  node_enumeration

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
