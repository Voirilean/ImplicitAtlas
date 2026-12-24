import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Rigid

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
theorem verify_open_rigid_zero_vertical_lift :
  ∀ (g n : ℕ) (hg : stableRange g n) (F : CurveFamilyData g n) (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B) (ξ : LiftVec F b),
    IsLift F b 0 ξ → ∀ z, ξ z = 0 :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.zero_vertical_lift
