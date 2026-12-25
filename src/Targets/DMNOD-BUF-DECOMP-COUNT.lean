import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Count

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}
theorem verify_count (D : WorkingCover F b) :
    D.δ = (F.obj b).val.curve.numNodes ∧
    ∃ s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N,
      Function.Injective s ∧ Set.range s = specialSet F b :=
  normalization_special_count D

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
