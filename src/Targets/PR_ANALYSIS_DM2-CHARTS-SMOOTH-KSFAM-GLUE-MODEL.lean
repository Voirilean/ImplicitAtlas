import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Local.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
theorem verify_ksfam_glue_model :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∀ p : Fin (3*g+n-3) → A.val.curve.N, Function.Injective p →
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) →
    ∃ (F : CurveFamilyData g n) (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val),
      (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) ∧ Nonempty (SchifferAtlas A p F b e) := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.existsSchifferAtlas
