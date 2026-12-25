import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Branch
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_branches {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b) :
    (∀ i j, Set.InjOn (D.Xb i j) (D.Ax i j) ∧ Set.InjOn (D.Yb i j) (D.Ay i j)) ∧
    (∀ i j, ∀ z ∈ D.Ax i j, deriv (D.Xb i j) z ≠ 0 ∧ D.Yb i j z = 0) ∧
    (∀ i j, ∀ z ∈ D.Ay i j, deriv (D.Yb i j) z ≠ 0 ∧ D.Xb i j z = 0) ∧
    (∀ (j : Fin D.δ) (ζ : ℂ), D.δr / 2 ≤ ‖ζ‖ → ‖ζ‖ < D.δr →
      (∃ i z, z ∈ D.Ax i j ∧ D.Xb i j z = ζ ∧ D.ψ i z b = D.Z j b ζ 0) ∧
      (∃ i z, z ∈ D.Ay i j ∧ D.Yb i j z = ζ ∧ D.ψ i z b = D.Z j b 0 ζ)) ∧
    (∀ j, (∃ i, (D.Ax i j).Nonempty) ∧ (∃ i, (D.Ay i j).Nonempty)) :=
  branch_facts D
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
