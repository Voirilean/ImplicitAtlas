import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Local

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}
theorem verify_local {D : WorkingCover F b} (C : NormalizationCharts D) (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (hs : Set.range s = specialSet F b) :
    (∀ w : NI D → (F.obj b).val.curve.N → ℂ,
      (∀ i, FieldOn (D := D) s (C.U i) (w i)) → D.Adm (readSol C w)) ∧
    (∀ (m : ℕ) (θ : NI D → NI D → (F.obj b).val.curve.N → ℂ)
      (κ : Fin m → NI D → NI D → (F.obj b).val.curve.N → ℂ)
      (t : Fin m → ℂ) (w : NI D → (F.obj b).val.curve.N → ℂ)
      (z : Dat D), SameData z (readDat C θ) →
      (∀ i j, ∀ x ∈ C.U i ∩ C.U j, θ i j x =
        (∑ a, t a * κ a i j x) + (w j x - w i x)) →
      DecompEq z (fun a => readDat C (κ a)) t (readSol C w)) :=
  local_transport C s hs

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
