import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JTrans.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_CORR_JTRANS :
    (∀ (F : FloerCylinderInput) (s : ℝ) (a : F.target.M) (y : F.target.E),
    y ∈ (F.localChart a).target → ∀ w, F.complexAt s a y (F.complexAt s a y w) = -w) ∧
  ∀ (F : FloerCylinderInput) (a b : F.target.M),
    IsOpen (correctedOverlap F a b) ∧
    ContDiffOn ℝ ∞ (correctedChartMap F a b) (correctedOverlap F a b) ∧
    MapsTo (correctedChartMap F a b) (correctedOverlap F a b) (F.localChart b).target ∧
    ∀ (s : ℝ) (y : F.target.E), y ∈ correctedOverlap F a b →
      ∀ w : F.target.E,
        (fderiv ℝ (correctedChartMap F a b) y) (F.complexAt s a y w) =
          F.complexAt s b (correctedChartMap F a b y) (fderiv ℝ (correctedChartMap F a b) y w) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.corrected_complex_geometry
