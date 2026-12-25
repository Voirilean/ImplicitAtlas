import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Branch
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_branch :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b),
    (∀ i j, ∀ z' ∈ D.Ax i j, deriv (D.Xb i j) z' ≠ 0 ∧ D.Yb i j z' = 0) ∧
    (∀ i j, ∀ z' ∈ D.Ay i j, deriv (D.Yb i j) z' ≠ 0 ∧ D.Xb i j z' = 0) ∧
    (∀ j, (∃ i, (D.Ax i j).Nonempty) ∧ (∃ i, (D.Ay i j).Nonempty)) :=
  fun g n F b D => NodalLinear.branch_facts D

end
