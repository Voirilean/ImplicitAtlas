import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_PROD :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
      (pc : ∀ t, AugmentedFlow.PushCoherent data t)
      {T U V : FlowTriple P} (d : ProdDatum T U V),
      Nonempty (ResolutionPinning.ProdData data coh oc pc d) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.prodData

end
