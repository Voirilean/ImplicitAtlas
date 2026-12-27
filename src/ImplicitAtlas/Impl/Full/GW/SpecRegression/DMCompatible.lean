import ImplicitAtlas.Specs.Full.GW.StableMaps

/-! Regression for FIX_GW_DM_COMPATIBLE: metrics that satisfy `GraphMetrics.DMCompatible`
cannot put the discrete topology on an infinite stable universal curve. -/

namespace ImplicitAtlas.Impl.Full.GW.SpecRegression.DMCompatible

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem finite_of_discrete {X : Type} [TopologicalSpace X] {D : GraphMetrics X}
    (hD : D.DMCompatible) {g k : ℕ} (h : DM.stableRange g k)
    (hd : letI := D.curves.points g k; DiscreteTopology (DM.PointedClasses g k)) :
    Finite (DM.PointedClasses g k) := by
  obtain ⟨⟨A, hA⟩, _⟩ := hD
  letI := D.curves.points g k
  haveI := hd
  haveI : CompactSpace (DM.PointedClasses g k) := (hA g k h).2.1.2.2.1
  exact finite_of_compact_of_discrete

end ImplicitAtlas.Impl.Full.GW.SpecRegression.DMCompatible
