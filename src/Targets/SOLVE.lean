import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Solve
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

theorem verify_solve :
  ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (D : NodalLinear.BufferedCover F b),
    (∀ x : NodalLinear.BufferedSol D, D.Adm x → D.Hom x → D.ZeroSol x) →
    (((∃ K : Fin (3 * g + n - 3 - D.δ) → NodalLinear.BufferedDat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : NodalLinear.BufferedDat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : NodalLinear.BufferedSol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j, z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j, z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z')) →
      ∀ z : NodalLinear.BufferedDat D, D.DatOk z → ∃ x : NodalLinear.BufferedSol D, D.Adm x ∧ D.Solves x z) ∧
     (((∀ z : NodalLinear.BufferedDat D, D.DatOk z → ∃ x : NodalLinear.BufferedSol D, D.Adm x ∧ D.Solves x z) →
      ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (z : NodalLinear.BufferedDat D), D.DatOk z →
      (∀ i j, ∀ z' ∈ D.Ov i j, ‖z.θ i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ax i j, ‖z.θx i j z'‖ ≤ M) →
      (∀ i j, ∀ z' ∈ D.Ay i j, ‖z.θy i j z'‖ ≤ M) →
      (∀ j, ‖z.s j‖ ≤ M) →
      ∃ x : NodalLinear.BufferedSol D, D.Adm x ∧ ‖x.v‖ ≤ C * M ∧
        (∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, ‖x.w i z'‖ ≤ C * M) ∧
        (∀ j, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖x.u j ζ‖ ≤ C * M ∧ ‖x.uy j ζ‖ ≤ C * M) ∧
        D.Solves x z))) :=
  fun g n F b D hinj => ⟨NodalLinear.solve D hinj, NodalLinear.solve_bounded D hinj⟩

end
