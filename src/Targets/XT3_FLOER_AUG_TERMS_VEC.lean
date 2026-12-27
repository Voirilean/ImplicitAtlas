import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Obs.Main

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_TERMS_VEC :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P),
      AugmentedFlow.ObsCoherent data t :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.obsCoherent

end
