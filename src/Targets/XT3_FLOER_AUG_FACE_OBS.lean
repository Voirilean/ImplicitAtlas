import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Obs.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FACE_OBS :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X),
      AugmentedFlow.ObsFaceCoherent data d :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.obsFaceNatural

end
