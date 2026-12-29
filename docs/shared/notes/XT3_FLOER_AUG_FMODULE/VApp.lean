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
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)



open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)


theorem thenHEq {L M N N' : HA.ComplexOf R} {s t : L ⟶ M} {u : M ⟶ N} {v : M ⟶ N'}
    (h : s=t) (k : HEq u v) (e : N=N') : HEq (s ≫ u) (t ≫ v) := by
  subst t N'
  obtain rfl := eq_of_heq k
  rfl

theorem endHEq {L M N : HA.ComplexOf R} {p : L ⟶ M} {q : L ⟶ N} {u : M ⟶ N}
    (h : p ≫ u = q) (e : M=N) (k : u=eqToHom e) : HEq p q := by
  subst N u q
  simp

theorem facHEq {T X : FlowTriple P} (e : FaceDatum T X) {s t : D.X.Strata X} (h : s ≤ t) :
    HEq ((bf coh oc pc faces e).app s t h) (fac (data:=data) e h) := by
  refine endHEq (postFace coh oc pc faces e h)
    (congrArg (shiftCx (-T.vdim)) (bdTerm_of_not data T _ (not_isTopPair_face e s t))) ?_
  change shiftMap (bdArrowApp data T (faceStratum_mono D.X e h)) (-T.vdim) = _
  rw [bdArrowApp,dif_neg (not_isTopPair_face e s t),shiftMap_eqToHom]

theorem prdHEq {T X Y : FlowTriple P} (d : ProdDatum T X Y) (pin : ProductInput data d)
    {s t : D.X.Strata X} {x y : D.X.Strata Y} (h : s ≤ t) (k : x ≤ y) :
    HEq (shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
      (prodApp pin h k)) (prd d pin h k) := by
  have hn := not_isTopPair_prod (D:=D) (d:=d) s t x y
  refine endHEq (postProd d pin h k)
    (congrArg (shiftCx (-T.vdim)) (bdTerm_of_not data T _ hn)) ?_
  rw [bdArrowApp,dif_neg hn,shiftMap_eqToHom]

theorem tensEq {K L M N : HA.ComplexOf R} {a a' : K ⟶ M} {b b' : L ⟶ N}
    (e : a=a') (f : b=b') : HA.tensorMap a b = HA.tensorMap a' b' := by subst a' b'; rfl

theorem fcast {T X : FlowTriple P} (e : FaceDatum T X) {s t : D.X.Strata X} (h : s ≤ t) :
    (bdg coh T).obj _ _ (faceStratum_mono D.X e h) =
      (rd coh T).obj _ _ (faceStratum_mono D.X e h) :=
  congrArg (shiftCx (-T.vdim)) (bdTerm_of_not data T _ (not_isTopPair_face e s t))

theorem pcast {T X Y : FlowTriple P} (d : ProdDatum T X Y)
    {s t : D.X.Strata X} {x y : D.X.Strata Y} (h : s ≤ t) (k : x ≤ y) :
    shiftCx (-T.vdim) (bdTerm data T (prodStratum_mono D.X d h k)) =
      shiftCx (-T.vdim) (relTerm data T (prodStratum_mono D.X d h k)) :=
  congrArg (shiftCx (-T.vdim))
    (bdTerm_of_not data T _ (not_isTopPair_prod (D:=D) (d:=d) s t x y))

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
  simp only [← Category.assoc,nf_nu]
  unfold nf
  simp only [ActObs.totalMap_reindex_comp]
  refine eq_of_heq (ActObs.totalMap_reindex_congr (G := fun T => bdg coh T) rfl
    _ _ _ _ (fun v => heq_of_eq (eqs v)) _ _ fun s t h => ?_)
  have qv := (thenHEq (postFace coh oc pc faces c h)
    (facHEq coh oc pc faces a (faceStratum_mono D.X c h))
    (fcast coh a (faceStratum_mono D.X c h))).trans
      ((hf h).trans (thenHEq (postFace coh oc pc faces d h)
        (facHEq coh oc pc faces b (faceStratum_mono D.X d h))
        (fcast coh b (faceStratum_mono D.X d h))).symm)
  dsimp only [rp, rf, HA.DiagramHom.comp, comapHom] 
  exact qv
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
  rewrite [nf_nu]
  symm
  have HV := prod_square (F₁ := rd coh X') (G₁ := rd coh Y) (K₁ := rd coh T')
    (F₂ := rd coh X) (G₂ := rd coh Y) (K₂ := bdg coh T)
    (faceStratum D.X e) (faceStratum_strictMono e) (fun s => s) strictMono_id
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (rf coh oc pc faces e) (HA.DiagramHom.id (rd coh Y))
    (bf coh oc pc faces e')
    (rp coh oc pc prods d') (bp coh oc pc prods d)
    (ezR coh X' Y) (ezR coh X Y) (fun p => (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => by
      have qv := (thenHEq (postProd d' (prods d').input h.1 h.2)
        (facHEq coh oc pc faces e' (prodStratum_mono D.X d' h.1 h.2))
        (fcast coh e' (prodStratum_mono D.X d' h.1 h.2))).trans
          ((hf h.1 h.2).trans (thenHEq
            (tensEq (postFace coh oc pc faces e h.1) (rfl : 𝟙 ((rd coh Y).obj _ _ h.2) = _))
            (prdHEq d (prods d).input (faceStratum_mono D.X e h.1) h.2)
            (pcast (data:=data) d (faceStratum_mono D.X e h.1) h.2)).symm)
      dsimp only [rp,rf,HA.DiagramHom.comp,comapHom,HA.DiagramHom.id,bp,diagProd,
        prodHom,tensorDiagramHom,bdApp,shiftedHom,bdArrow,rd,bdg,HA.Diagram.tensor,
        shiftDiagram,relDiag,bdDiag,comapDiagram] at qv ⊢
      exact qv)
  exact HV.trans (congrArg (fun m => HA.tensorMap
    (HA.totalMap (rf coh oc pc faces e) ≫ reindexTotal (faceStratum D.X e) (faceStratum_strictMono e)
      (rd coh X)) m ≫ prodTotal coh oc pc prods d) (totalId (rd coh Y)))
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
  rewrite [nf_nu]
  symm
  have HV := prod_square (F₁ := rd coh X) (G₁ := rd coh Y') (K₁ := rd coh T')
    (F₂ := rd coh X) (G₂ := rd coh Y) (K₂ := bdg coh T) 
    (fun s => s) strictMono_id (faceStratum D.X e) (faceStratum_strictMono e)
    (faceStratum D.X e') (faceStratum_strictMono e')
    (fun p => prodStratum D.X d' p.1 p.2) (prodStratum_strictMono d')
    (fun p => prodStratum D.X d p.1 p.2) (prodStratum_strictMono d)
    (HA.DiagramHom.id (rd coh X)) (rf coh oc pc faces e)
    (bf coh oc pc faces e')
    (rp coh oc pc prods d') (bp coh oc pc prods d)
    (ezR coh X Y') (ezR coh X Y) (fun p => (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ p.1 p.2).symm)
    (fun p q h => by
      have qv := (thenHEq (postProd d' (prods d').input h.1 h.2)
        (facHEq coh oc pc faces e' (prodStratum_mono D.X d' h.1 h.2))
        (fcast coh e' (prodStratum_mono D.X d' h.1 h.2))).trans
          ((hf h.1 h.2).trans (thenHEq
            (tensEq (rfl : 𝟙 ((rd coh X).obj _ _ h.1) = _) (postFace coh oc pc faces e h.2))
            (prdHEq d (prods d).input h.1 (faceStratum_mono D.X e h.2))
            (pcast (data:=data) d h.1 (faceStratum_mono D.X e h.2))).symm)
      dsimp only [rp,rf,HA.DiagramHom.comp,comapHom,HA.DiagramHom.id,bp,diagProd,
        prodHom,tensorDiagramHom,bdApp,shiftedHom,bdArrow,rd,bdg,HA.Diagram.tensor,
        shiftDiagram,relDiag,bdDiag,comapDiagram] at qv ⊢
      exact qv)
  exact HV.trans (congrArg (fun m => HA.tensorMap m
    (HA.totalMap (rf coh oc pc faces e) ≫ reindexTotal (faceStratum D.X e) (faceStratum_strictMono e)
      (rd coh Y)) ≫ prodTotal coh oc pc prods d) (totalId (rd coh X)))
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
  have HV := ezTriple (rd coh A₁) (rd coh B) (rd coh C) (rd coh T₁)
    (rd coh T₂) (bdg coh T)
    (fun q => prodStratum D.X d₁ q.1 q.2) (prodStratum_strictMono d₁)
    (fun q => prodStratum D.X d₂ q.1 q.2) (prodStratum_strictMono d₂)
    (fun q => prodStratum D.X d₃ q.1 q.2) (prodStratum_strictMono d₃)
    (fun q => prodStratum D.X d₄ q.1 q.2) (prodStratum_strictMono d₄)
    (rp coh oc pc prods d₁) (bp coh oc pc prods d₂)
    (rp coh oc pc prods d₃) (bp coh oc pc prods d₄)
    (ezR coh A₁ B) (ezR coh T₁ C) (ezR coh B C) (ezR coh A₁ T₂)
    (prodStratum_assoc D.X d₁ d₂ d₃ d₄) (fun x s y t z u h₁ h₂ h₃ => by
      have k := pcast (data:=data) d₂ (prodStratum_mono D.X d₁ h₁ h₂) h₃
      have l := thenHEq
        (tensEq (postProd d₁ (prods d₁).input h₁ h₂) (rfl : 𝟙 ((rd coh C).obj z u h₃) = _))
        (prdHEq d₂ (prods d₂).input (prodStratum_mono D.X d₁ h₁ h₂) h₃) k
      have qv := (thenHEq (rfl : (assocIso ((rd coh A₁).obj x s h₁) ((rd coh B).obj y t h₂)
          ((rd coh C).obj z u h₃)).inv = _) l k).trans
        ((hf h₁ h₂ h₃).trans (thenHEq
          (tensEq (rfl : 𝟙 ((rd coh A₁).obj x s h₁) = _) (postProd d₃ (prods d₃).input h₂ h₃))
          (prdHEq d₄ (prods d₄).input h₁ (prodStratum_mono D.X d₃ h₂ h₃))
          (pcast (data:=data) d₄ h₁ (prodStratum_mono D.X d₃ h₂ h₃))).symm)
      dsimp only [rp,rf,HA.DiagramHom.comp,comapHom,HA.DiagramHom.id,bp,diagProd,
        prodHom,tensorDiagramHom,bdApp,shiftedHom,bdArrow,rd,bdg,HA.Diagram.tensor,
        shiftDiagram,relDiag,bdDiag,comapDiagram] at qv ⊢
      exact qv)
  exact HV
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
