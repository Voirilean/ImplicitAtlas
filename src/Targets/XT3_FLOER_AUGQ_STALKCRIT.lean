import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.StalkCrit

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_STALKCRIT :
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {R : Type} [CommRing R] {F G : ImplicitAtlas.Full.HA.KComplex R X}
    (u : ImplicitAtlas.Full.HA.KArrow F G),
    ImplicitAtlas.Full.HA.homK F → ImplicitAtlas.Full.HA.homK G →
    ImplicitAtlas.Full.HA.CompactCech.lowerVanishing F →
    ImplicitAtlas.Full.HA.CompactCech.lowerVanishing G →
    (∀ (x : X) (i : ℤ), Function.Bijective
      (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i)) →
    ∀ (K : ImplicitAtlas.KSet X) (i : ℤ),
      Function.Bijective (HomologicalComplex.homologyMap (u.app K) i) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.quasiIso_of_stalks_ring

end
