import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Local.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
theorem verify_ksfam_glue_local :
  ∀ (r R : ℝ), 0 < r → r < R →
  ∃ δ : ℝ, 0 < δ ∧
    let D : Set (ℂ × ℂ) := {q | ‖q.1‖ < δ ∧ r < ‖q.2‖ ∧ ‖q.2‖ < R}
    ∃ c : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      c.source = D ∧ (∀ q ∈ D, c q = (q.1, q.2 + q.1 / q.2)) ∧
      ContDiffOn ℂ ω c D ∧ ContDiffOn ℂ ω c.symm c.target := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.schifferAnnulus
