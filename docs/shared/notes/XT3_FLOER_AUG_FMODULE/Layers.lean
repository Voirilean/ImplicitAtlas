import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VApp
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Degree
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)



open Degree

theorem layers (h : Raw data (fun d => (prods d).input)) :
    virtualComparisons coh oc pc faces prods := by
  obtain ⟨hp,hf,hl,hr⟩ := h
  apply normalized
  refine ⟨?_,?_,?_,?_⟩
  · intro T T₁ T₂ A₁ B C a b c d
    rw [np_nu,np_nu]
    apply compareAssociative _ (prodTotal coh oc pc prods b) _ (prodTotal coh oc pc prods d)
    refine vtriple coh oc pc prods a b c d ?_
    intro x x' y y' z z' u v w
    exact ptriple (sameLayer (prodStratum_assoc D.X a b c d x y z)
      (prodStratum_assoc D.X a b c d x' y' z'))
      (prdDegree a (prods a).input u v) (prdDegree b (prods b).input _ w)
      (prdDegree c (prods c).input v w) (prdDegree d (prods d).input u _)
      (hp a b c d u v w)
  · intro T X Y V a b c d h₁ h₂ h₃
    refine vff coh oc pc faces a b c d h₁ h₂ h₃ ?_
    intro s t u
    have e := faceStratum_faceStratum D.X a b c d h₁ h₂ h₃
    exact funiq (sameLayer (e s) (e t))
      (fcomp (facDegree (data:=data) c u) (facDegree a _))
      (fcomp (facDegree (data:=data) d u) (facDegree b _)) (hf a b c d h₁ h₂ h₃ u)
  · intro T X Y U V d e d' e' h₁ h₂
    rw [← Category.assoc (np coh oc pc prods d'),np_nu,← tensorHom_id]
    have l : HA.tensorMap (nf coh oc pc faces e ≫ nu coh X) (𝟙 _) ≫ prodTotal coh oc pc prods d =
        prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
      refine vleft coh oc pc faces prods d e d' e' h₁ h₂ ?_
      intro x x' y y' u v
      have eqs := prodStratum_faceStratum_left D.X d e d' e' h₁ h₂
      exact puniq (sameLayer (eqs x y).symm (eqs x' y').symm)
        (pcomp (prdDegree d' (prods d').input u v) (facDegree e' _))
        (compP (facDegree (data:=data) e u) (fid (layer data Y v))
          (prdDegree d (prods d).input _ _))
        (hl d e d' e' h₁ h₂ u v)
    unfold np
    rw [← Category.assoc, compareTensor_natural, Category.assoc, Category.assoc]
    exact congrArg (compareTensor _ _ ≫ ·) l
  · intro T X Y U V d e d' e' h₁ h₂
    rw [← Category.assoc (np coh oc pc prods d'),np_nu,← id_tensorHom]
    have l : HA.tensorMap (𝟙 _) (nf coh oc pc faces e ≫ nu coh Y) ≫ prodTotal coh oc pc prods d =
        prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
      refine vright coh oc pc faces prods d e d' e' h₁ h₂ ?_
      intro x x' y y' u v
      have eqs := prodStratum_faceStratum_right D.X d e d' e' h₁ h₂
      exact puniq (sameLayer (eqs x y).symm (eqs x' y').symm)
        (pcomp (prdDegree d' (prods d').input u v) (facDegree e' _))
        (compP (fid (layer data X u)) (facDegree (data:=data) e v)
          (prdDegree d (prods d).input _ _))
        (hr d e d' e' h₁ h₂ u v)
    unfold np
    rw [← Category.assoc, compareTensor_natural, Category.assoc, Category.assoc]
    exact congrArg (compareTensor _ _ ≫ ·) l
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
