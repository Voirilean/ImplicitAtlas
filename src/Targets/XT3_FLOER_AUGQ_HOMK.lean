import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.HomK

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_HOMK :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R),
    ImplicitAtlas.Full.HA.homK (ImplicitAtlas.Full.VA.virtualRel A R hU) ∧
      ImplicitAtlas.Full.HA.CompactCech.lowerVanishing (ImplicitAtlas.Full.VA.virtualRel A R hU) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.homK_virtualRel

end
