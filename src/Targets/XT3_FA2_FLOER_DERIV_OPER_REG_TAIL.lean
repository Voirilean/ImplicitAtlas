import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_OPER_REG_TAIL :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (cs ct : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
      ∀ η : FloerForms x.raw, IsPeriodicAE η → AntiLinearForm x.raw η →
        FloerWeakEquation C .trajectory ξ η →
        ∀ (d : Fin 2) (b : Bool), IsFloerTail (x.raw.k - 1) x.raw.δ ct.cut
          (x.raw.tubeExpr b (ct.tube b) (fun y => η y (planeDir d))) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.isFloerTail
