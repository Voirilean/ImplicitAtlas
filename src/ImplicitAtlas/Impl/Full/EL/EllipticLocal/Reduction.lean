import ImplicitAtlas.Specs.Full.EL.EllipticLocal

namespace ImplicitAtlas.Full.EL

/-- The reduction in Lemma B.5.2. In particular no global weak equation or
regularity of the extension is needed as input. -/
theorem chartNodeRemovability_of_local (hr : ChartInteriorRegularity)
    (hb : ChartDefectEstimate) (hv : ChartDefectVanishing) : ChartNodeRemovability := by
  intro ι inst D U N ho he hN hs k hk u η hu hη hreg hp
  have bound := hb D U ho he u η hu hη (chartLocallyBounded_of_continuous hu)
    (chartLocallyBounded_of_continuous hη)
  have supp := D.support_of_punctured U u η hN hs hp
  have hw : D.WeakEquation U u η :=
    ⟨hu.locallyIntegrableOn ho.measurableSet, hη.locallyIntegrableOn ho.measurableSet,
      hv D U ho he u η N hu hη supp bound⟩
  exact ⟨hw, hr D U ho he k (le_trans (by decide : 1 ≤ 6) hk) u η hw (.inr hu) hreg⟩

/-- The removability statement in the bundle follows from the other
analytic obligations. -/
theorem localEllipticAnalysis_of_estimates (hr : ChartInteriorRegularity)
    (hi : ChartInteriorEstimate) (hb : ChartDefectEstimate)
    (hv : ChartDefectVanishing) : LocalEllipticAnalysis :=
  ⟨hr, hi, hb, hv, chartNodeRemovability_of_local hr hb hv⟩

end ImplicitAtlas.Full.EL
