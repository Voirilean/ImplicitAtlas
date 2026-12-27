import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Specs.Full.FA.FaceExtendCompositeBundle
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FaceExtendReduce.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA


theorem verify_XT3_FLOER_AUG_FACE_EXT_REDUCE :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u),
      AugmentedCoherence.FaceExtendCompositeBundle data d hs h →
      AugmentedFlow.extendMap data X hs h ≫ AugmentedFlow.faceVirtual data d hs =
        AugmentedFlow.faceVirtual data d (hs.trans h) ≫
          AugmentedFlow.extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h) :=
  @AugmentedCoherence.FaceExtendReduce.faceExtendComm_of_bundle

end
