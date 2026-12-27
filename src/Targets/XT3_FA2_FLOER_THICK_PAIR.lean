import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Pair.Basic

open MeasureTheory ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_THICK_PAIR :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
      (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ) (b : ℕ)
      (n : Fin b → RowNode L.data),
      L.data.Admissible k δb δm → g.Legal → g.Nodal n →
        (∃ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
          IsThickenedFloerPair M D Dhol) ∧
        ∀ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
          IsThickenedFloerPair M D Dhol →
            FiniteDimensional ℝ ↥(LinearMap.range M.finite.toLinearMap) ∧
            IsCompactOperator M.spatial ∧ IsCompactOperator (D - Dhol) ∧
            fredholmCondition Dhol ∧ fredholmCondition D ∧
            operatorIndex D = operatorIndex Dhol ∧
            operatorIndex Dhol =
              operatorIndex (M.R.opW.comp (RowEvaluations.subspace L M.ev).subtypeL) +
                (Module.finrank ℝ L.E : ℤ) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              fredholmCondition (M.path t) ∧ operatorIndex (M.path t) = operatorIndex Dhol :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Pair.proved
