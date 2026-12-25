import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Transport

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}
theorem verify_transport {D : WorkingCover F b} (C : NormalizationCharts D) :
    (∀ i x, x ∈ C.U i → factor C i x ≠ 0) ∧
    (∀ i (S : Set (F.obj b).val.curve.N), IsOpen S → S ⊆ C.U i →
      ∀ f : (F.obj b).val.curve.N → ℂ,
        HolField S f ↔ DifferentiableOn ℂ (localField C i f)
          (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' S)) ∧
    (∀ i j z, z ∈ D.Ov i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.G i j) z * factor C (pi D j) (C.p (pi D i) z)) ∧
    (∀ i j z, z ∈ D.Ax i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.Xb i j) z * factor C (xi D j) (C.p (pi D i) z)) ∧
    (∀ i j z, z ∈ D.Ay i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.Yb i j) z * factor C (yi D j) (C.p (pi D i) z)) :=
  normalization_transport C

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
