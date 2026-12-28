import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_FLOER_AUG_PROD_SSTAR :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
      (pc : ∀ t, AugmentedFlow.PushCoherent data t)
      {T U V : FlowTriple P} (d : ProdDatum T U V) (pin : AugmentedFlow.ProductInput data d)
      (hp : AugmentedFlow.ProductCoherent pin) (op : AugmentedFlow.ObsProdCoherent data pin)
      (ez : ImplicitAtlas.Full.HA.EZCommutes (AugmentedFlow.relDiag (coh U))
        (AugmentedFlow.relDiag (coh V)))
      (ezObs : ImplicitAtlas.Full.HA.EZCommutes (AugmentedFlow.obsDiag (oc U))
        (AugmentedFlow.obsDiag (oc V))),
      AugmentedFlow.SStarProd op (oc U) (oc V) (oc T) (cohX := coh U) (cohY := coh V)
        (cohT := coh T) hp (pc U) (pc V) (pc T) ez ezObs :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar.sStarProd

end
