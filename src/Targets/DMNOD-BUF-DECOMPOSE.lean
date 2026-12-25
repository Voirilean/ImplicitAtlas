import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Decompose
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
theorem verify_buffered_decompose {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
    (hg : stableRange g n) :
    ∃ K : Fin (3 * g + n - 3 - D.δ) → Dat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : Dat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : Sol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j, z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j, z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z') :=
  decompose_buffered D hg
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
