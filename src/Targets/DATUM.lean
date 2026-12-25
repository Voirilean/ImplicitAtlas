import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Datum
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_datum :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.NodalCover F b),
    (∀ i j, IsOpen (D.Ov i j)) ∧
    (∀ i j, IsOpen (D.Ax i j) ∧ IsOpen (D.Ay i j) ∧ IsOpen (D.Dom i j)) ∧
    (∀ i j, D.Ax i j ⊆ D.Dom i j ∧ D.Ay i j ⊆ D.Dom i j ∧ D.Ax i j ∩ D.Ay i j = ∅) ∧
    (∀ i j, ∀ z' ∈ D.Dom i j, D.Xb i j z' * D.Yb i j z' = 0) ∧
    (∀ i j, DifferentiableOn ℂ (D.Xb i j) (D.Dom i j) ∧ DifferentiableOn ℂ (D.Yb i j) (D.Dom i j)) ∧
    (∀ i j, DifferentiableOn ℂ (D.G i j) (D.Ov i j)) ∧
    (∀ i j, ∀ z' ∈ D.Ov i j, D.ψ i z' b ∈ D.W j ∧ D.G i j z' ∈ Metric.ball (0 : ℂ) D.r ∧
      D.ψ j (D.G i j z') b = D.ψ i z' b ∧ D.G j i (D.G i j z') = z' ∧ deriv (D.G i j) z' ≠ 0) ∧
    (∀ i j k, ∀ z' ∈ D.Ov i j, D.G i k z' = D.G j k (D.G i j z')) ∧
    (∀ i j, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z' b ∈ D.W j →
      D.G i j z' ∈ Metric.ball (0 : ℂ) D.r → z' ∈ D.Ov i j) :=
  fun g n F b D => NodalLinear.cover_basic D

end
