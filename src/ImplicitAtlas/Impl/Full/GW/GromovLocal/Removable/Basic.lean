import ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable.Extension
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic

/-! # Removal of singularities: continuous extension followed by regularity -/

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable.Basic

theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
    GromovInteriorFacts J → GromovAnnulusDecay J → GromovRemovable J := by
  intro E X _ _ _ _ M J hI hA u hu hE
  obtain ⟨v, hc, heq, hh, hdec⟩ := Removable.extend hI hA u hu hE
  exact ⟨v, ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic.proved M J hI hA v hc hh hdec,
    heq⟩

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable.Basic
