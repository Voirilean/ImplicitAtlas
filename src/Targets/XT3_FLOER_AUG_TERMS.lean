import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Terms.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_TERMS :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P),
      AugmentedFlow.Coherent data t ∧ AugmentedFlow.ObsCoherent data t ∧
        AugmentedFlow.PushCoherent data t :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.terms

end
