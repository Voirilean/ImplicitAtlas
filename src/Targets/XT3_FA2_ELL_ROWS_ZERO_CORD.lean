import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic

open MeasureTheory ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS_ZERO_CORD :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∀ Z : ZeroOrderPart L k δb δm R, IsCompactOperator Z.ordinary :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.proved
