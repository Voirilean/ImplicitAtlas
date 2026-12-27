/-
Bundle of geometric compatibility data for the commutation of the face maps with the
enlargement maps (Pardon, arXiv:1309.2370v6, Definition 7.2.4, (7.3.3), (7.3.7)).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Main

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.GA
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]

/-- The composite index embedding from the indices of `A_{≥ u}` to those of the face of
`A_{≥ u'}` along a face and a restriction. -/
def faceExtendCompositeIdx {T X : FlowTriple P} (d : FaceDatum T X)
    {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u)
    (c : cornerIndex D A.index X u) : cornerIndex D A.index T (faceStratum D.X d u') :=
  faceIdx A.index d u' (restrIdx A.index h c)

/-- The geometric compatibility of the two composite enlargements (face after restriction,
restriction after face) with the single enlargement along the composite identification. -/
def FaceExtendCompositeBundle
    (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
    {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u) : Prop :=
  ∃ (g_c : GA.RestrictionValid (AugmentedFlow.closedA data T (faceStratum_mono D.X d hs))
      (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h)))
    (φ_c : AugmentedFlow.AtlasMap (AugmentedFlow.closedA data X (hs.trans h))
      ((AugmentedFlow.closedA data T (faceStratum_mono D.X d hs)).restrict
        (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h)) g_c)),
    (∀ c : cornerIndex D A.index X u,
      (φ_c.idx c).val = faceExtendCompositeIdx (D := D) (A := A) d hs h c) ∧
    (∀ (I J : Finset (cornerIndex D A.index X u)) (ee : I ⊆ J)
      (eeL : enlI (AugmentedFlow.restrMap data X hs h) I ⊆
        enlI (AugmentedFlow.restrMap data X hs h) J)
      (m : ℤ) (y : ((partialRel (AugmentedFlow.closedA data X (hs.trans h)) R I J).obj
        (fullSupport _)).X m),
      HEq
        (enlMap R (AugmentedFlow.faceRestrMap data d hs) (data.faceCycle d u').val
          (enlI (AugmentedFlow.restrMap data X hs h) I)
          (enlI (AugmentedFlow.restrMap data X hs h) J) eeL m
          (enlMap R (AugmentedFlow.restrMap data X hs h) (data.restrCycle X u' u h).val
            I J ee m y))
        (enlMap R φ_c (data.cycleOn T (faceStratum D.X d u')
          (Finset.univ \ GA.upSet
            (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h)) Finset.univ)).val
          I J ee m y)) ∧
    (∀ (I J : Finset (cornerIndex D A.index X u)) (ee : I ⊆ J)
      (eeR : enlI (AugmentedFlow.faceRestrMap data d (hs.trans h)) I ⊆
        enlI (AugmentedFlow.faceRestrMap data d (hs.trans h)) J)
      (m : ℤ) (y : ((partialRel (AugmentedFlow.closedA data X (hs.trans h)) R I J).obj
        (fullSupport _)).X m),
      HEq
        (enlMap R (AugmentedFlow.restrMap data T (faceStratum_mono D.X d hs)
              (faceStratum_mono D.X d h))
            (data.restrCycle T (faceStratum D.X d u') (faceStratum D.X d u)
              (faceStratum_mono D.X d h)).val
          (enlI (AugmentedFlow.faceRestrMap data d (hs.trans h)) I)
          (enlI (AugmentedFlow.faceRestrMap data d (hs.trans h)) J) eeR m
          (enlMap R (AugmentedFlow.faceRestrMap data d (hs.trans h))
            (data.faceCycle d u).val I J ee m y))
        (enlMap R φ_c (data.cycleOn T (faceStratum D.X d u')
          (Finset.univ \ GA.upSet
            (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h)) Finset.univ)).val
          I J ee m y))

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
