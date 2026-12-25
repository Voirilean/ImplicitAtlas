import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Datum
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_nodal_datum : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → ∀ (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∃ D : BufferedNodalCover F b,
      0 < D.δr ∧ D.δr < D.δrPlus ∧ D.V ⊆ D.Vn ∧
      (∀ y, F.F.proj y = b → (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), D.ψ i z b = y) ∨
        ∃ j, y ∈ D.O j ∧ ‖D.X j y‖ < D.δr/2 ∧ ‖D.Y j y‖ < D.δr/2) ∧
      (∀ j a, a ∈ D.Vn → ∀ x y : ℂ, ‖x‖ ≤ D.δr → ‖y‖ ≤ D.δr → x*y = D.τ j a →
        D.Z j a x y ∈ D.Oplus j ∧ F.F.proj (D.Z j a x y) = a ∧
          D.X j (D.Z j a x y) = x ∧ D.Y j (D.Z j a x y) = y) :=
  exists_buffered_nodal_cover
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
