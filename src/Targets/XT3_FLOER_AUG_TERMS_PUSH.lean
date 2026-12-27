import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_TERMS_PUSH :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P),
      ∀ {s s' u' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u') (hu : u' ≤ u),
        AugmentedFlow.shiftMap (AugmentedFlow.extendMap data t (h.trans h') hu) (s.codim : ℤ) ≫
            AugmentedFlow.pushMap data t h h' =
          AugmentedFlow.pushMap data t h (h'.trans hu) ≫
            AugmentedFlow.shiftMap (AugmentedFlow.extendMap data t h' hu) (s'.codim : ℤ) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.extendPush

end
