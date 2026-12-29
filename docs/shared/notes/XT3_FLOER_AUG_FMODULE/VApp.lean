import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VPost
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)



open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)

section
variable {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
  (c : FaceDatum X V) (d : FaceDatum Y V) (h₁ : a.k.val < b.k.val)
  (h₂ : c.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val)

include h₁ h₂ h₃

theorem vff
    (hf : ∀ {s t : D.X.Strata V} (h : s ≤ t),
      HEq (fac (data := data) c h ≫ fac a (faceStratum_mono D.X c h))
        (fac (data := data) d h ≫ fac b (faceStratum_mono D.X d h))) :
    nf coh oc pc faces c ≫ nu coh X ≫ nf coh oc pc faces a =
      nf coh oc pc faces d ≫ nu coh Y ≫ nf coh oc pc faces b := by
  have eqs := faceStratum_faceStratum D.X a b c d h₁ h₂ h₃
  rw [← Category.assoc, ← Category.assoc, nf_nu, nf_nu]
  unfold nf
  erw [ActObs.totalMap_reindex_comp, ActObs.totalMap_reindex_comp]
  refine eq_of_heq (ActObs.totalMap_reindex_congr (G := fun T => bdg coh T) rfl
    _ _ _ _ (fun v => heq_of_eq (eqs v)) _ _ fun s t h => ?_)
  refine cancelBd coh (eqs s) (eqs t) (not_isTopPair_face a _ _) _ _ ?_
  dsimp only [rf, HA.DiagramHom.comp, comapHom]
  rw [Category.assoc (_ ≫ _), Category.assoc (_ ≫ _), postFace, postFace, postFace, postFace]
  exact hf h
end
section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂

theorem vleft
    (hf : ∀ {x x' : D.X.Strata X'} {y y' : D.X.Strata Y} (h : x ≤ x') (k : y ≤ y'),
      HEq (prd d' (prods d').input h k ≫ fac (data := data) e' (prodStratum_mono D.X d' h k))
        (HA.tensorMap (fac (data := data) e h) (𝟙 _) ≫
          prd d (prods d).input (faceStratum_mono D.X e h) k)) :
    HA.tensorMap (nf coh oc pc faces e ≫ nu coh X) (𝟙 _) ≫
      prodTotal coh oc pc prods d =
      prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
  rw [nf_nu]
  symm
  erw [← totalId (rd coh Y)]
  refine prod_square (F₁ := rd coh X') (G₁ := rd coh Y) (K₁ := rd coh T')
    (F₂ := rd coh X) (G₂ := rd coh Y) (K₂ := bdg coh T)
    (faceStratum D.X e) (faceStratum_strictMono e) (fun s => s) strictMono_id
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (rf coh oc pc faces e) (HA.DiagramHom.id (rd coh Y))
    (bf coh oc pc faces e')
    (rp coh oc pc prods d') (bp coh oc pc prods d)
    (ezR coh X' Y) (ezR coh X Y) (fun p => (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => ?_)
  refine cancelBd coh (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ p.1 p.2).symm
    (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ q.1 q.2).symm
    (not_isTopPair_face e' _ _) _ _ ?_
  rcases p with ⟨x,y⟩
  rcases q with ⟨x',y'⟩
  rcases h with ⟨u,v⟩
  dsimp only [rp, rf, HA.DiagramHom.comp, comapHom, HA.DiagramHom.id]
  rw [Category.assoc (_ ≫ _), Category.assoc (HA.tensorMap _ _), postFace, postFace]
  dsimp only [bp, diagProd, prodHom, tensorDiagramHom, bdApp, shiftedHom, bdArrow]
  rw [postProd, postProd]
  exact hf u v
end
section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂

theorem vright
    (hf : ∀ {x x' : D.X.Strata X} {y y' : D.X.Strata Y'} (h : x ≤ x') (k : y ≤ y'),
      HEq (prd d' (prods d').input h k ≫ fac (data := data) e' (prodStratum_mono D.X d' h k))
        (HA.tensorMap (𝟙 _) (fac (data := data) e k) ≫
          prd d (prods d).input h (faceStratum_mono D.X e k))) :
    HA.tensorMap (𝟙 _) (nf coh oc pc faces e ≫ nu coh Y) ≫
      prodTotal coh oc pc prods d =
      prodRel coh oc pc prods d' ≫ nf coh oc pc faces e' := by
  rw [nf_nu]
  symm
  erw [← totalId (rd coh X)]
  refine prod_square (F₁ := rd coh X) (G₁ := rd coh Y') (K₁ := rd coh T')
    (F₂ := rd coh X) (G₂ := rd coh Y) (K₂ := bdg coh T) 
    (fun s => s) strictMono_id (faceStratum D.X e) (faceStratum_strictMono e)
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (HA.DiagramHom.id (rd coh X)) (rf coh oc pc faces e)
    (bf coh oc pc faces e')
    (rp coh oc pc prods d') (bp coh oc pc prods d)
    (ezR coh X Y') (ezR coh X Y) (fun p => (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => ?_)
  refine cancelBd coh (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ p.1 p.2).symm
    (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ q.1 q.2).symm
    (not_isTopPair_face e' _ _) _ _ ?_
  rcases p with ⟨x,y⟩
  rcases q with ⟨x',y'⟩
  rcases h with ⟨u,v⟩
  dsimp only [rp, rf, HA.DiagramHom.comp, comapHom, HA.DiagramHom.id]
  rw [Category.assoc (_ ≫ _), Category.assoc (HA.tensorMap _ _), postFace, postFace]
  dsimp only [bp, diagProd, prodHom, tensorDiagramHom, bdApp, shiftedHom, bdArrow]
  rw [postProd, postProd]
  exact hf u v
end
section
variable {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)

theorem vtriple
    (hf : ∀ {x x' : D.X.Strata A₁} {y y' : D.X.Strata B} {z z' : D.X.Strata C}
      (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
      HEq ((assocIso ((rd coh A₁).obj x x' u) ((rd coh B).obj y y' v) ((rd coh C).obj z z' w)).inv ≫
        HA.tensorMap (prd d₁ (prods d₁).input u v) (𝟙 _) ≫
          prd d₂ (prods d₂).input (prodStratum_mono D.X d₁ u v) w)
        (HA.tensorMap (𝟙 _) (prd d₃ (prods d₃).input v w) ≫
          prd d₄ (prods d₄).input u (prodStratum_mono D.X d₃ v w))) :
    HA.tensorMap (prodRel coh oc pc prods d₁) (𝟙 _) ≫ prodTotal coh oc pc prods d₂ =
      (assocIso (rk coh A₁) (rk coh B) (rk coh C)).hom ≫
        HA.tensorMap (𝟙 _) (prodRel coh oc pc prods d₃) ≫ prodTotal coh oc pc prods d₄ := by
  refine ezTriple (rd coh A₁) (rd coh B) (rd coh C) (rd coh T₁)
    (rd coh T₂) (bdg coh T)
    (fun q => prodStratum D.X d₁ q.1 q.2) (prodStratum_strictMono d₁)
    (fun q => prodStratum D.X d₂ q.1 q.2) (prodStratum_strictMono d₂)
    (fun q => prodStratum D.X d₃ q.1 q.2) (prodStratum_strictMono d₃)
    (fun q => prodStratum D.X d₄ q.1 q.2) (prodStratum_strictMono d₄)
    (rp coh oc pc prods d₁) (bp coh oc pc prods d₂)
    (rp coh oc pc prods d₃) (bp coh oc pc prods d₄)
    (ezR coh A₁ B) (ezR coh T₁ C) (ezR coh B C) (ezR coh A₁ T₂)
    (prodStratum_assoc D.X d₁ d₂ d₃ d₄) ?_
  intro x s y t z u h₁ h₂ h₃
  refine cancelBd coh (prodStratum_assoc D.X d₁ d₂ d₃ d₄ x y z)
    (prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u)
    (not_isTopPair_prod _ _ _ _) _ _ ?_
  dsimp only [rp, HA.DiagramHom.comp, comapHom]
  rw [Category.assoc, Category.assoc (HA.tensorMap _ _), Category.assoc (HA.tensorMap _ _)]
  dsimp only [bp, diagProd, prodHom, tensorDiagramHom, bdApp, shiftedHom, bdArrow]
  rw [postProd, postProd, postProd, postProd]
  exact hf h₁ h₂ h₃
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
