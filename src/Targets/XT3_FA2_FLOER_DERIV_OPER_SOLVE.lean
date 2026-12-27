import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_OPER_SOLVE :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (c : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ c.sourceCarrier →
      ∃ η : FloerForms x.raw, IsPeriodicAE η ∧ AntiLinearForm x.raw η ∧
        FloerWeakEquation C .trajectory ξ η :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Solve.exists_solution
