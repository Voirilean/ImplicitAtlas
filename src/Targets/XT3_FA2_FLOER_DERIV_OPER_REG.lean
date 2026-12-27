import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Regularity.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_OPER_REG :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (cs ct : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
      ∀ η : FloerForms x.raw, IsPeriodicAE η → AntiLinearForm x.raw η →
        FloerWeakEquation C .trajectory ξ η → η ∈ ct.targetCarrier :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Regularity.mem_targetCarrier
