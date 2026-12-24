import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_compat (g n : ℕ) (P : CurvePatch g n)
    (hP : ImplicitAtlas.Full.WT.HolomorphicPatch P)
    (huniv : ∀ (Q : CurveFamilyData g n) (b : P.B) (c : Q.B)
      (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification (P.toData hP) Q b c e)) :
    VersalPatch P :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic.versalPatch_of_classification g n P hP huniv
