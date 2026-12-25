import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_coordinates {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b) :
    (∀ j, D.O j ⊆ D.Oplus j) ∧
    (∀ j a, a ∈ D.Vn → ∀ x y : ℂ, ‖x‖ < D.δr → ‖y‖ < D.δr → x*y = D.τ j a →
      D.Z j a x y ∈ D.O j ∧ F.F.proj (D.Z j a x y) = a ∧
        D.X j (D.Z j a x y) = x ∧ D.Y j (D.Z j a x y) = y) ∧
    (∀ y, F.F.proj y = b → (∀ j, ¬ (y ∈ D.O j ∧ ‖D.X j y‖ < D.δr/2 ∧ ‖D.Y j y‖ < D.δr/2)) →
      ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z b = y) ∧
    (∀ i j, IsOpen (D.Ov i j)) ∧
    (∀ i j, IsOpen (D.Ax i j) ∧ IsOpen (D.Ay i j) ∧ IsOpen (D.Dom i j)) ∧
    (∀ i j, D.Ax i j ⊆ D.Dom i j ∧ D.Ay i j ⊆ D.Dom i j ∧ D.Ax i j ∩ D.Ay i j = ∅) ∧
    (∀ i j, ∀ z ∈ D.Dom i j, D.Xb i j z * D.Yb i j z = 0) ∧
    (∀ i j, DifferentiableOn ℂ (D.Xb i j) (D.Dom i j) ∧ DifferentiableOn ℂ (D.Yb i j) (D.Dom i j)) ∧
    (∀ i j, DifferentiableOn ℂ (D.G i j) (D.Ov i j)) ∧
    (∀ i j, ∀ z ∈ D.Ov i j, D.ψ i z b ∈ D.W j ∧ D.G i j z ∈ Metric.ball (0 : ℂ) D.r ∧
      D.ψ j (D.G i j z) b = D.ψ i z b ∧ D.G j i (D.G i j z) = z ∧ deriv (D.G i j) z ≠ 0) ∧
    (∀ i j k, ∀ z ∈ D.Ov i j, D.G i k z = D.G j k (D.G i j z)) ∧
    (∀ i j, ∀ z ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z b ∈ D.W j →
      D.G i j z ∈ Metric.ball (0 : ℂ) D.r → z ∈ D.Ov i j) :=
  ⟨D.O_subset, D.work_inverse, D.exists_exterior_disc, cover_basic D⟩
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
