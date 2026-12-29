import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_FLOER_AUG_PROD_NATURAL :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      {T U V : FlowTriple P} (d : ProdDatum T U V) (pin : AugmentedFlow.ProductInput data d),
      AugmentedFlow.ProductCoherent pin ∧ AugmentedFlow.ObsProdCoherent data pin :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural.productNatural

end
