import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Specs.Full.FA.FaceExtendCompositeBundle
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FaceExtendGeom.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FaceExtendReduce.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

/-- Pardon (7.3.7), Definition 7.2.4: the face maps commute with the maps decreasing `u`. -/
theorem faceExtendComm {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u) :
      AugmentedFlow.extendMap data X hs h ≫ AugmentedFlow.faceVirtual data d hs =
        AugmentedFlow.faceVirtual data d (hs.trans h) ≫
          AugmentedFlow.extendMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h) :=
  @AugmentedCoherence.FaceExtendReduce.faceExtendComm_of_bundle
    Z P D A inferInstance R inferInstance data T X d s u' u hs h
    (@AugmentedCoherence.FaceExtendGeom.faceExtendCompositeBundle
      Z P D A inferInstance R inferInstance data T X d s u' u hs h)

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
