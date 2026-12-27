import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Closed.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_OPER_CLOSED :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (cs ct : FloerNormChoice x.raw) (ξs : ℕ → FloerAlong x.raw) (ηs : ℕ → FloerForms x.raw)
      (ξ : FloerAlong x.raw) (η : FloerForms x.raw),
      (∀ n, ξs n ∈ cs.sourceCarrier) → (∀ n, ηs n ∈ ct.targetCarrier) →
      ξ ∈ cs.sourceCarrier → η ∈ ct.targetCarrier →
      Filter.Tendsto (fun n => cs.sourceNorm (ξs n - ξ)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => ct.targetNorm (ηs n - η)) Filter.atTop (nhds 0) →
      (∀ n, FloerWeakEquation C .trajectory (ξs n) (ηs n)) →
      FloerWeakEquation C .trajectory ξ η :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Closed.weakEquation_of_tendsto
