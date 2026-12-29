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

theorem leftOuter {E K L M N U : SuperComplex R}
    (f : E ⟶ K) (q : E ⊗ L ⟶ N) (v : N ⟶ U) (g : U ⟶ M)
    (p : HA.tensorCx K L ⟶ M) (r : HA.tensorCx E L ⟶ U)
    (e : q ≫ v = compareTensor E L ≫ r)
    (h : HA.tensorMap f (𝟙 L) ≫ p = r ≫ g) :
    (f ▷ L) ≫ compareTensor K L ≫ p = q ≫ v ≫ g := by
  rw [← Category.assoc q,e,← tensorHom_id,← Category.assoc,compareTensor_natural,
    Category.assoc,Category.assoc,h]

theorem rightOuter {E K L M N U : SuperComplex R}
    (f : E ⟶ L) (q : K ⊗ E ⟶ N) (v : N ⟶ U) (g : U ⟶ M)
    (p : HA.tensorCx K L ⟶ M) (r : HA.tensorCx K E ⟶ U)
    (e : q ≫ v = compareTensor K E ≫ r)
    (h : HA.tensorMap (𝟙 K) f ≫ p = r ≫ g) :
    (K ◁ f) ≫ compareTensor K L ≫ p = q ≫ v ≫ g := by
  rw [← Category.assoc q,e,← id_tensorHom,← Category.assoc,compareTensor_natural,
    Category.assoc,Category.assoc,h]

theorem tripleOuter {K L M U V W X Y : SuperComplex R}
    (a : K ⊗ L ⟶ X) (r : X ⟶ U) (b : HA.tensorCx U M ⟶ W)
    (c : L ⊗ M ⟶ Y) (s : Y ⟶ V) (d : HA.tensorCx K V ⟶ W)
    (p : HA.tensorCx K L ⟶ U) (q : HA.tensorCx L M ⟶ V)
    (e : a ≫ r = compareTensor K L ≫ p)
    (f : c ≫ s = compareTensor L M ≫ q)
    (h : HA.tensorMap p (𝟙 M) ≫ b = (assocIso K L M).hom ≫ HA.tensorMap (𝟙 K) q ≫ d) :
    ((a ≫ r) ▷ M) ≫ compareTensor U M ≫ b =
      (α_ K L M).hom ≫ (K ◁ (c ≫ s)) ≫ compareTensor K V ≫ d := by
  rw [e,f]
  exact compareAssociative p b q d h

theorem layers (h : Raw data (fun d => (prods d).input)) :
    virtualComparisons coh oc pc faces prods := by
  obtain ⟨hp,hf,hl,hr⟩ := h
  apply normalized
  refine ⟨?_,?_,?_,?_⟩
  · intro T T₁ T₂ A₁ B C a b c d
    refine tripleOuter (np coh oc pc prods a) (nu coh T₁) (prodTotal coh oc pc prods b)
      (np coh oc pc prods c) (nu coh T₂) (prodTotal coh oc pc prods d)
      (prodRel coh oc pc prods a) (prodRel coh oc pc prods c)
      (np_nu coh oc pc prods a) (np_nu coh oc pc prods c) ?_
    refine vtriple coh oc pc prods a b c d ?_
    intro x x' y y' z z' u v w
    have hh := ptriple (sameLayer (data:=data) (prodStratum_assoc D.X a b c d x y z)
      (prodStratum_assoc D.X a b c d x' y' z'))
      (prdDegree a (prods a).input u v) (prdDegree b (prods b).input (prodStratum_mono D.X a u v) w)
      (prdDegree c (prods c).input v w) (prdDegree d (prods d).input u (prodStratum_mono D.X c v w))
      (hp a b c d u v w)
    dsimp only [rd,shiftDiagram,relDiag,layer,Frame.p,relTerm] at hh ⊢
    exact hh
  · intro T X Y V a b c d h₁ h₂ h₃
    refine vff coh oc pc faces a b c d h₁ h₂ h₃ ?_
    intro s t u
    have e := faceStratum_faceStratum D.X a b c d h₁ h₂ h₃
    have hh := funiq (sameLayer (data:=data) (e s) (e t))
      (fcomp (facDegree (data:=data) c u) (facDegree (data:=data) a (faceStratum_mono D.X c u)))
      (fcomp (facDegree (data:=data) d u) (facDegree (data:=data) b (faceStratum_mono D.X d u))) (hf a b c d h₁ h₂ h₃ u)
    dsimp only [rd,shiftDiagram,relDiag,layer,Frame.p,relTerm] at hh ⊢
    exact hh
  · intro T X Y U V d e d' e' h₁ h₂
    have l : HA.tensorMap (nf coh oc pc faces e ≫ nu coh X) (𝟙 _) ≫ prodTotal coh oc pc prods d =
        prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
      refine vleft coh oc pc faces prods d e d' e' h₁ h₂ ?_
      intro x x' y y' u v
      have eqs := prodStratum_faceStratum_left D.X d e d' e' h₁ h₂
      have hh := puniq (sameLayer (data:=data) (eqs x y).symm (eqs x' y').symm)
        (pcomp (prdDegree d' (prods d').input u v) (facDegree (data:=data) e' (prodStratum_mono D.X d' u v)))
        (compP (facDegree (data:=data) e u) (fid (layer data Y v))
          (prdDegree d (prods d).input (faceStratum_mono D.X e u) v))
        (hl d e d' e' h₁ h₂ u v)
      dsimp only [rd,shiftDiagram,relDiag,layer,Frame.p,relTerm] at hh ⊢
      exact hh
    exact leftOuter (nf coh oc pc faces e ≫ nu coh X) (np coh oc pc prods d')
      (nu coh V) (nf coh oc pc faces e') (prodTotal coh oc pc prods d)
      (prodRel coh oc pc prods d') (np_nu coh oc pc prods d') l
  · intro T X Y U V d e d' e' h₁ h₂
    have l : HA.tensorMap (𝟙 _) (nf coh oc pc faces e ≫ nu coh Y) ≫ prodTotal coh oc pc prods d =
        prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
      refine vright coh oc pc faces prods d e d' e' h₁ h₂ ?_
      intro x x' y y' u v
      have eqs := prodStratum_faceStratum_right D.X d e d' e' h₁ h₂
      have hh := puniq (sameLayer (data:=data) (eqs x y).symm (eqs x' y').symm)
        (pcomp (prdDegree d' (prods d').input u v) (facDegree (data:=data) e' (prodStratum_mono D.X d' u v)))
        (compP (fid (layer data X u)) (facDegree (data:=data) e v)
          (prdDegree d (prods d).input u (faceStratum_mono D.X e v)))
        (hr d e d' e' h₁ h₂ u v)
      dsimp only [rd,shiftDiagram,relDiag,layer,Frame.p,relTerm] at hh ⊢
      exact hh
    exact rightOuter (nf coh oc pc faces e ≫ nu coh Y) (np coh oc pc prods d')
      (nu coh V) (nf coh oc pc faces e') (prodTotal coh oc pc prods d)
      (prodRel coh oc pc prods d') (np_nu coh oc pc prods d') l
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
