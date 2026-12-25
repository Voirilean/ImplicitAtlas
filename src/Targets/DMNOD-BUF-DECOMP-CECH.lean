import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Cech

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}
theorem verify_cech {D : WorkingCover F b} (C : NormalizationCharts D) (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (hs : Set.range s = specialSet F b) :
    (∀ z : Dat D, D.DatOk z →
      ∃ θ, CechOk C s θ ∧ SameData z (readDat C θ)) ∧
    (∀ θ, CechOk C s θ → D.DatOk (readDat C θ)) :=
  cech_transport C s hs

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
