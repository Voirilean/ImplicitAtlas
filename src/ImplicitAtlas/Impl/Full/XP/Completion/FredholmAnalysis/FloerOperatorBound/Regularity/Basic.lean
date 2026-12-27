import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic

/-!
Pardon, arXiv:1309.2370v6, (C.13.4): every periodic anti-linear solution of the weak linearised
Floer equation belongs to the target space `W^{k-1,2,δ}`.  This is the assembly of the local
`W^{k-1,2}` regularity (`RegularityLocal.mem_local`) and of the weighted estimate on the two ends
(`RegularityTail.isFloerTail`).
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Regularity

open ImplicitAtlas.Full.EL

/-- A weak solution of the linearised Floer equation belongs to the carrier of the target. -/
theorem mem_targetCarrier : ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (cs ct : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
    ∀ η : FloerForms x.raw, IsPeriodicAE η → AntiLinearForm x.raw η →
      FloerWeakEquation C .trajectory ξ η → η ∈ ct.targetCarrier := by
  intro x C cs ct ξ hξ η hηp ha hw
  exact ⟨hηp, ha, fun d => ⟨RegularityLocal.mem_local x C cs ξ hξ η hηp hw d,
    fun b => RegularityTail.isFloerTail x C cs ct ξ hξ η hηp ha hw d b⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Regularity
