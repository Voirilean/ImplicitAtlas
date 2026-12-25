import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_smooth (g n : ℕ) (h : stableRange g n) (A : StableMarked g n)
    (hA : A.val.curve.nodes = ∅) :
    ∃ P : CurvePatch g n, VersalPatch P ∧
      DMcoarsePoint (markedRelation g n) A ∈ Set.range P.base :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic.exists_versal_smooth g n h A hA
