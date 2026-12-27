import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Main

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_TERMS_EXT :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P),
      (∀ {s u : D.X.Strata t} (h : s ≤ u),
        AugmentedFlow.extendMap data t h le_rfl = 𝟙 _) ∧
      (∀ {s u'' u' u : D.X.Strata t} (hs : s ≤ u'') (h' : u'' ≤ u') (h : u' ≤ u),
        AugmentedFlow.extendMap data t (hs.trans h') h ≫ AugmentedFlow.extendMap data t hs h' =
          AugmentedFlow.extendMap data t hs (h'.trans h)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.extendSelfTrans

end
