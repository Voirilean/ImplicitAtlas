import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_FLOER_AUG_PROD_INPUT :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      {T U V : FlowTriple P} (d : ProdDatum T U V),
      Nonempty (AugmentedFlow.ProductInput data d) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput.productInput_nonempty

end
