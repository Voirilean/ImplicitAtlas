import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Extend.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FACE_EXT :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u),
      AugmentedFlow.extendMap data X hs h ≫ AugmentedFlow.faceVirtual data d hs =
        AugmentedFlow.faceVirtual data d (hs.trans h) ≫
          AugmentedFlow.extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.faceExtendComm

end
