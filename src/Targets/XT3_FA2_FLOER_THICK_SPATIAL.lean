import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial.Basic

open MeasureTheory ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_THICK_SPATIAL :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
      (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → g.Legal →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∃ spatial : R.XsW →L[ℝ] R.XtW,
          IsCompactOperator spatial ∧
          ∀ w s η, R.relSW w s → R.relTW (spatial w) η →
            (∀ a, ∀ᵐ y ∂(volume.restrict (L.data.puncturedTarget a)),
              η.1 a y = (g.Z a y).mulVec (s.1 a y)) ∧
              ∀ e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).region.strip), η.2 e y = 0 :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Spatial.proved
