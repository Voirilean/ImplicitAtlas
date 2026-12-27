import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.Basic

/-! # Equivariance of the obstruction steps (7.3.7)--(7.3.9) -/

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

section Flow
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : AugmentationData Ab R)
include geom

theorem transObs :
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I),
    StepSymm (Ab.atlas t u).atlas.lab (Ab.atlas t u').atlas.lab
      (fun g => GA.rhoMap (Ab.atlas t u).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas t u').atlas.lab Finset.univ g)
      (CellSteps.transObsStep geom h i l r Y) := by
  intro t s u s' u' h i l r I Y
  refine ⟨fun g => GA.rhoMap_mapsTo _ _ g, fun g' => GA.rhoMap_mapsTo _ _ g', fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund t u' c.1)
  · refine ⟨(oldElt (restrMap geom t (l.trans i) r) g' :), fun c => newRho g' c,
      fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · exact (obsStep_equivariant (restrMap geom t (l.trans i) r) g' x _ rfl v :)
    · exact (obsStep_equivariant (restrMap geom t (l.trans i) r) g' x _ rfl v :)

theorem faceObs :
  ∀ (T X : FA.FlowTriple P) (d : FA.FaceDatum T X) (u : D.X.Strata X)
    (I I' : Type) (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid),
    StepSymm (Ab.atlas X u).atlas.lab (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab
      (fun g => GA.rhoMap (Ab.atlas X u).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab Finset.univ g)
      (CellSteps.faceObsStep geom d u Y Y' φY hφY) := by
  intro T X d u I I' Y Y' φY hφY
  refine ⟨fun g => GA.rhoMap_mapsTo _ _ g, fun g' => GA.rhoMap_mapsTo _ _ g', fun c => ?_,
    fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund T (FA.faceStratum D.X d u) c.1)
  · refine ⟨(oldElt (faceRestrMap geom d (le_refl u)) g' :), fun c => newRho g' c,
      fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · exact (obsStep_equivariant (faceRestrMap geom d (le_refl u)) g' x _ rfl v :)
    · exact (obsStep_equivariant (faceRestrMap geom d (le_refl u)) g' x _ rfl v :)

end Flow

section Product
variable {N : ℕ} {P : FA.Generators.{0,0} (FA.SemiBase.stdSimplex N)}
  {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  {geom : AugmentationData Ab R} {T X Y : FA.FlowTriple P} {d : FA.ProdDatum T X Y}
  (pin : ProductInput geom d)

theorem prodObs :
  ∀ (uX : D.X.Strata X) (uY : D.X.Strata Y) (I : Type) (M : MFSet I),
    StepSymmProd (Ab.atlas X uX).atlas.lab (Ab.atlas Y uY).atlas.lab
      (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab
      (fun g => GA.rhoMap (Ab.atlas X uX).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas Y uY).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab Finset.univ g)
      (CellSteps.prodObsStep pin uX uY M) := by
  intro uX uY I M
  refine ⟨fun g => GA.rhoMap_mapsTo _ _ g, fun g => GA.rhoMap_mapsTo _ _ g,
    fun g' => GA.rhoMap_mapsTo _ _ g', fun c => ?_, fun g' => ?_⟩
  · exact seed_closed R _ _ _ (geom.seedAt_isFund T (FA.prodStratum D.X d uX uY) c.1)
  · have hlab := (pin.exterior (le_refl uX) (le_refl uY)).isProduct.lab
    refine ⟨(VA.productGammaLeft hlab (oldElt (pin.ident (le_refl uX) (le_refl uY)) g') :),
      (VA.productGammaRight hlab (oldElt (pin.ident (le_refl uX) (le_refl uY)) g') :),
      fun c => newRho g' c, fun c => seed_invariant R _ _ _ _, fun x v => ?_, fun x v => ?_⟩
    · exact (obsStep_equivariant (pin.ident (le_refl uX) (le_refl uY)) g' _ _
        (obsE_equivariant hlab _ x) v :)
    · exact (obsStep_equivariant (pin.ident (le_refl uX) (le_refl uY)) g' _ _
        (obsE_equivariant hlab _ x) v :)

end Product

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry
end
