import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS_EVAL :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ConstrainedRowsExist L k δb δm R :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.proved
