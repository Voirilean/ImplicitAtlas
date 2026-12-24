import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

theorem verify_ksfam_open :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n),
    (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
    ∀ b : F.B, KSInjective F b →
      ∃ U : Set F.B, IsOpen U ∧ b ∈ U ∧ ∀ x ∈ U, KSInjective F x :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.ksInjectiveOpen
