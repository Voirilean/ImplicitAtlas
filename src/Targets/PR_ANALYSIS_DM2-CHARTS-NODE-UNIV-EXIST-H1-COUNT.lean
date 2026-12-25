import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Count

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

theorem verify_pr_analysis_dm2_charts_node_univ_exist_h1_count :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n),
    A.val.curve.numNodes ≤ 3*g+n-3 →
    ∀ (s : Fin (n+2*A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
      Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
      ∀ [Fintype (ConnectedComponents A.val.curve.N)],
        (∀ K : ConnectedComponents A.val.curve.N,
          stableRange (A.val.curve.componentGenus K) (specialOn A.val K).ncard) ∧
        (∑ K : ConnectedComponents A.val.curve.N,
          (3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3)) =
          3*g+n-3-A.val.curve.numNodes :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.nodal_component_budget
