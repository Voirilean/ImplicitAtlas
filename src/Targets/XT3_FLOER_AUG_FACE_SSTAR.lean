import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.SStar.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FACE_SSTAR :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
      (pc : ∀ t, AugmentedFlow.PushCoherent data t)
      {T X : FlowTriple P} (d : FaceDatum T X) (face : AugmentedFlow.FaceCoherent data d)
      (obsFace : AugmentedFlow.ObsFaceCoherent data d),
      AugmentedFlow.SStarFace obsFace (oc X) (oc T) (cohX := coh X) (cohT := coh T) face
        (pc X) (pc T) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.sStarFaceComm

end
