import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Comparison.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS_CMP :
    LinearizedPerturbationAnalysis →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ConstrainedComparison L k δb δm R :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Comparison.proved
