import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Pin
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Terms.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Main

/-! Assembly of the two systems of compatible maps in Pardon §7.3. -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

def products (data : AugmentationData A R) :
    ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
      ProdData data (coherent data) (obsCoherent data) (pushCoherent data) d :=
  fun d => Classical.choice (prodData data _ _ _ d)

abbrev facesOf (data : AugmentationData A R) :
    ∀ {T X : FlowTriple P} (d : FaceDatum T X),
      FaceData data (coherent data) (obsCoherent data) (pushCoherent data) d :=
  faceData data _ _ _

theorem assemble (data : AugmentationData A R)
    (hv : virtualComparisons (coherent data) (obsCoherent data) (pushCoherent data)
      (facesOf data) (products data))
    (ho : obstructionComparisons (coherent data) (obsCoherent data) (pushCoherent data)
      (facesOf data) (products data)) :
      ∃ (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
        (pc : ∀ t, AugmentedFlow.PushCoherent data t)
        (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
          ResolutionPinning.FaceData data coh oc pc d)
        (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
          ResolutionPinning.ProdData data coh oc pc d)
        (relF : FModule (SuperComplex R) P)
        (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
        (bdF : FModule (SuperComplex R) P)
        (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
        (obsF : FModule (SuperComplex R) P)
        (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
        (bdArrow : bdF ⟶ relF) (sS : FModule.Hom relF obsF),
        ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods ∧
        ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods ∧
        (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
          AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) ∧
        (∀ t, sS.app t ≫ (obsIso t).hom =
          (relIso t).hom ≫ AugmentedFlow.sStar (pc t) (coh t) (oc t)) ∧
        (∀ t, Cofibrant R (obsF.obj t)) ∧
        (∀ t, relF.Supp t → D.X.Supp t) ∧ (∀ t, obsF.Supp t → D.X.Supp t) ∧
        (∀ t, Finite (FModule.Strata obsF t)) := by
  let c := coherent data
  let o := obsCoherent data
  let z := pushCoherent data
  let W := relF c o z (facesOf data) (products data) hv
  let B := bdF c o z (facesOf data) (products data) hv
  let E := obsF c o z (facesOf data) (products data) ho
  have hs : ∀ t, E.Supp t → D.X.Supp t :=
    suppOfZero E fun t ht => (augmented_isZero_of_not_supp ht (c t) (o t)).2.2
  refine ⟨c, o, z, facesOf data, products data, W, fun _ => Iso.refl _, B,
    fun _ => Iso.refl _, E, fun _ => Iso.refl _, boundary _ _ _ hv,
    pushHom _ _ _ _ _ hv ho, virtualPinned _ _ _ _ _ hv, obstructionPinned _ _ _ _ _ ho,
    ?_, ?_, fun t => obsCofibrant (o t), ?_, hs, finiteStrata E hs⟩
  · intro t
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · intro t
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · exact suppOfZero W fun t ht => shiftedZero (-t.vdim)
      (augmented_isZero_of_not_supp ht (c t) (o t)).1

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
