/-
Assembly of the face-map coherence laws for the augmented flow diagrams
(Pardon §7.3, (7.3.7), Definition 7.3.3, and (7.3.10)):
`FaceCoherent`, `ObsFaceCoherent`, and `SStarFace` packaged as `ResolutionPinning.FaceData`.
-/
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Extend.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Push.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Obs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.SStar.Main

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.FA.AugmentedFlow

private theorem shiftCast_natural {R : Type} [CommRing R] {C E : HA.ComplexOf R} (f : C ⟶ E)
    (a b c : ℤ) (h : c = a + b) :
    shiftMap f c ≫ shiftCast a b c h E =
      shiftCast a b c h C ≫ shiftMap (shiftMap f b) a := by
  ext q : 1
  have e : q - c = q - a - b := by omega
  change f.f (q - c) ≫ (E.XIsoOfEq e).hom = (C.XIsoOfEq e).hom ≫ f.f (q - a - b)
  generalize q - a - b = m at e
  subst e
  simp

/-- Term-level naturality of the face map `faceComp` with respect to `relMap`. -/
theorem faceCoherent {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X) :
    FaceCoherent data d where
  natural {a b c e} h i l r := by
    unfold relMap
    rw [Category.assoc, facePushComm data d l i, ← Category.assoc]
    unfold faceComp
    rw [← Category.assoc, ← shiftMap_comp, faceExtendComm data d (l.trans i) r, shiftMap_comp]
    have hnat := shiftCast_natural
      (extendMap data T (faceStratum_mono D.X d (l.trans i)) (faceStratum_mono D.X d r))
      (-1) ((faceStratum D.X d a).codim : ℤ) (a.codim : ℤ)
      (by rw [codim_faceStratum]; push_cast; ring)
    simp only [Category.assoc]
    rw [← Category.assoc (shiftMap (extendMap data T _ _) _), hnat]
    simp only [Category.assoc, shiftMap_comp]

/-- Package of the face-map coherence laws `ResolutionPinning.FaceData` for a face datum `d`. -/
theorem faceData {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R)
    (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    {T X : FlowTriple P} (d : FaceDatum T X) :
    ResolutionPinning.FaceData data coh oc pc d where
  face := faceCoherent data d
  obsFace := obsFaceNatural data d
  sStar := sStarFaceComm data coh oc pc d (faceCoherent data d) (obsFaceNatural data d)

end ImplicitAtlas.Full.FA.AugmentedCoherence
