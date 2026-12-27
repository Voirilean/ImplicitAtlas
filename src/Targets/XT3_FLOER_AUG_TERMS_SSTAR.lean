import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Main

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_TERMS_SSTAR :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) (t : FlowTriple P),
      (∀ {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u),
        AugmentedFlow.shiftMap (AugmentedFlow.pushMap data t h h') (-t.vdim) ≫
            AugmentedFlow.pushApp data t h' =
          AugmentedFlow.pushApp data t (h.trans h')) ∧
      (∀ {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u),
        AugmentedFlow.shiftMap (AugmentedFlow.shiftMap (AugmentedFlow.extendMap data t hs h)
              (s.codim : ℤ)) (-t.vdim) ≫ AugmentedFlow.pushApp data t hs =
          AugmentedFlow.pushApp data t (hs.trans h) ≫ AugmentedFlow.obsMap data t h) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.sStarTerms

end
