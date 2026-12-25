import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JDiff.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_CORR_JDIFF :
    ∀ (F : FloerCylinderInput) (s : ℝ) (a b : F.target.M) (y : F.target.E),
    y ∈ correctedOverlap F a b → ∀ v w : F.target.E,
      let f := correctedChartMap F a b
      let L := fderiv ℝ f y
      let H := fderiv ℝ (fderiv ℝ f) y
      L (fderiv ℝ (F.complexAt s a) y v w) + H v (F.complexAt s a y w) =
        fderiv ℝ (F.complexAt s b) (f y) (L v) (L w) + F.complexAt s b (f y) (H v w) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_complex_transition_deriv
