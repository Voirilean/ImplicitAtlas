import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Push.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FACE_PUSH :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s s' u : D.X.Strata X} (h : s ≤ s') (h' : s' ≤ u),
      AugmentedFlow.pushMap data X h h' ≫ AugmentedFlow.faceComp data d h' =
        AugmentedFlow.faceComp data d (h.trans h') ≫
          AugmentedFlow.shiftMap (AugmentedFlow.pushMap data T (faceStratum_mono D.X d h)
            (faceStratum_mono D.X d h')) (-1) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.facePushComm

end
