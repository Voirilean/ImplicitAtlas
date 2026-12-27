import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_OPER_REG_LOC :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (cs : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
      ∀ η : FloerForms x.raw, IsPeriodicAE η →
        FloerWeakEquation C .trajectory ξ η →
        ∀ d : Fin 2, x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => η y (planeDir d)) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.mem_local
