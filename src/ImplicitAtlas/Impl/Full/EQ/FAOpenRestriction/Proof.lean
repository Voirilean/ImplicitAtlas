import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Maps
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellFace
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.MixedIndex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleIndex

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
open FA.ResolutionPullback.Atlas FA.AugmentedCoherence.FM

private theorem imageH {α β γ : Type} [hb : DecidableEq β] [hc : DecidableEq γ]
    {f : α → β} {g : α → γ} {I : Finset α} (e : β = γ)
    (h : ∀ a, HEq (f a) (g a)) : HEq (I.image f) (I.image g) := by
  subst γ
  obtain rfl := Subsingleton.elim hb hc
  exact heq_of_eq (Finset.image_congr (fun a _ => eq_of_heq (h a)))

private theorem unionH {α β : Type} [ha : DecidableEq α] [hb : DecidableEq β]
    {I J : Finset α} {K L : Finset β} (e : α = β) (h : HEq I K) (k : HEq J L) :
    HEq (I ∪ J) (K ∪ L) := by
  subst β
  obtain rfl := Subsingleton.elim ha hb
  rw [eq_of_heq h,eq_of_heq k]

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} (g : CornerIdentification A)

/-- Use the position identities of the F-module to pin the output chart in
each original compatibility law, before reflecting it to the open pieces. -/
theorem lawFF {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
    (c : FaceDatum X V) (e : FaceDatum Y V) (h₁ : a.k.val < b.k.val)
    (h₂ : c.k.val = b.k.val - 1) (h₃ : e.k.val = a.k.val) (x : Point A V) :
    ptFace g a (ptFace g c x) = ptFace g b (ptFace g e x) := by
  rcases x with ⟨s,I,y⟩
  have hs := faceStratum_faceStratum D.X a b c e h₁ h₂ h₃ s
  refine ptEq hs ?_ (g.face_face a b c e h₁ h₂ h₃ s I y)
  simp only [ptFace,pt,Finset.image_image]
  exact imageH (congrArg (cornerIndex D A.index T) hs)
    (ffIdx (A := A) a b c e h₁ h₂ h₃ s)

theorem lawL {T X Y X' T' : FlowTriple P} (d : ProdDatum T X Y)
    (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
    (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
    (x : Point A X') (y : Point A Y) :
    ptProd g d (ptFace g e x) y = ptFace g e' (ptProd g d' x y) := by
  rcases x with ⟨s,I,x⟩
  rcases y with ⟨t,J,y⟩
  have hs := prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ s t
  have hk := congrArg (cornerIndex D A.index T) hs
  have hi := leftIdx (A := A) d e d' e' h₁ h₂ s t
  refine ptEq hs ?_ (g.prod_face_left d e d' e' h₁ h₂ s t I J (x,y))
  simp only [ptFace,ptProd,pt,disj_image,Finset.image_union,Finset.image_image]
  exact unionH hk (imageH hk (fun a => hi (.inl a))) (imageH hk (fun a => hi (.inr a)))

theorem lawR {T X Y Y' T' : FlowTriple P} (d : ProdDatum T X Y)
    (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
    (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
    (x : Point A X) (y : Point A Y') :
    ptProd g d x (ptFace g e y) = ptFace g e' (ptProd g d' x y) := by
  rcases x with ⟨s,I,x⟩
  rcases y with ⟨t,J,y⟩
  have hs := prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ s t
  have hk := congrArg (cornerIndex D A.index T) hs
  have hi := rightIdx (A := A) d e d' e' h₁ h₂ s t
  refine ptEq hs ?_ (g.prod_face_right d e d' e' h₁ h₂ s t I J (x,y))
  simp only [ptFace,ptProd,pt,disj_image,Finset.image_union,Finset.image_image]
  exact unionH hk (imageH hk (fun a => hi (.inl a))) (imageH hk (fun a => hi (.inr a)))

theorem lawA {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
    (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
    (x : Point A A₁) (y : Point A B) (z : Point A C) :
    ptProd g d₂ (ptProd g d₁ x y) z = ptProd g d₄ x (ptProd g d₃ y z) := by
  rcases x with ⟨s,I,x⟩
  rcases y with ⟨t,J,y⟩
  rcases z with ⟨u,K,z⟩
  have hs := prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u
  have hk := congrArg (cornerIndex D A.index T) hs
  refine ptEq hs ?_ (g.prod_assoc d₁ d₂ d₃ d₄ s t u I J K x y z)
  simp only [ptFace,ptProd,pt,disj_image,Finset.image_union,Finset.image_image,Finset.union_assoc]
  exact unionH hk (imageH hk (idxA (A := A) d₁ d₂ d₃ d₄ s t u))
    (unionH hk (imageH hk (idxB (A := A) d₁ d₂ d₃ d₄ s t u))
      (imageH hk (idxC (A := A) d₁ d₂ d₃ d₄ s t u)))

end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A} (hv : CompatibleOpens i V)

/-- The seven coherence laws are reflected through the original chart embeddings. -/
def ids : CornerIdentification (smaller hv) where
  restr := res hv
  face := fun d => fac hv d
  prod := fun d => prd hv d
  restr_isRestriction t s u h := (makeRestr hv t s u h).choose_spec.1
  face_isRestriction d s := (makeFace hv d s).choose_spec.1
  prod_isRestrictionOfProd d s u := (makeProd hv d s u).choose_spec.1
  restr_level t s u h I y := by
    apply (i.stratum t).injective
    rw [upLevel hv,upLevel hv,cmpR]
    exact A.identification.restr_level _ _ _ _ _ _
  face_level d s I y := by
    apply (i.stratum _).injective
    rw [upLevel hv,cmpF,faceEq,upLevel hv]
    exact A.identification.face_level _ _ _ _
  prod_level d s u I J y := by
    rcases y with ⟨x,y⟩
    apply (i.stratum _).injective
    rw [upLevel hv,cmpP,prodEq,upLevel hv,upLevel hv]
    exact A.identification.prod_level _ _ _ _ _ _
  restr_trans t s u v h k I y hy hy' hz := by
    apply upInj hv
    rw [cmpR,cmpR]
    have hy₀ := upper hv t s v (h.trans k) hy
    have hy₁ := upper hv t u v k hy'
    have hz₀ : (A.atlas t (i.stratum t u)).chartLevel _
        (A.identification.restr t _ _ ((i.stratum t).monotone k) _
          ⟨(geo hv t v).e I y,hy₁⟩) ≤ ⟨i.stratum t s,(i.stratum t).monotone h⟩ := by
      apply Subtype.mk_le_mk.mpr
      rw [A.identification.restr_level]
      exact hy₀
    refine Eq.trans ?_ (ptRestr A.identification (hy := hz₀) rfl (cmpR hv t u v k I y hy')).symm
    refine ptEq rfl ?_ (A.identification.restr_trans t _ _ _ _ _ _ _ hy₀ hy₁ hz₀)
    simp only [pt,Finset.image_image]
    rfl
  face_restr d s u h I y hy hz := by
    apply upInj hv
    rw [cmpF,cmpR,cmpR]
    have hy₀ := upper hv _ s u h hy
    have hz₀ : (A.atlas _ (faceStratum E.X d (i.stratum _ u))).chartLevel _
        (A.identification.face d _ _ ((geo hv _ u).e I y)) ≤
        ⟨faceStratum E.X d (i.stratum _ s),faceStratum_mono E.X d ((i.stratum _).monotone h)⟩ := by
      apply Subtype.mk_le_mk.mpr
      rw [A.identification.face_level]
      exact faceStratum_mono E.X d hy₀
    refine Eq.trans ?_ (ptRestr A.identification (hy := hz₀) (faceEq i d s)
      (cmpF hv d u I y)).symm
    refine ptEq rfl ?_ (A.identification.face_restr d _ _ _ _ _ hy₀ hz₀)
    simp only [pt,Finset.image_image]
    rfl
  prod_restr d s s' u u' h k I J y hy hy' hz := by
    rcases y with ⟨x,y⟩
    apply upInj hv
    rw [cmpP,cmpR,cmpR,cmpR]
    have hy₀ := upper hv _ s s' h hy
    have hy₁ := upper hv _ u u' k hy'
    have hz₀ : (A.atlas _ (prodStratum E.X d (i.stratum _ s') (i.stratum _ u'))).chartLevel _
        (A.identification.prod d _ _ _ _ ((geo hv _ s').e I x,(geo hv _ u').e J y)) ≤
        ⟨prodStratum E.X d (i.stratum _ s) (i.stratum _ u),
          prodStratum_mono E.X d ((i.stratum _).monotone h) ((i.stratum _).monotone k)⟩ := by
      apply Subtype.mk_le_mk.mpr
      rw [A.identification.prod_level]
      exact prodStratum_mono E.X d hy₀ hy₁
    refine Eq.trans ?_ (ptRestr A.identification (hy := hz₀) (prodEq i d s u)
      (cmpP hv d s' u' I J x y)).symm
    refine ptEq rfl ?_ (A.identification.prod_restr d _ _ _ _ _ _ _ _
      ((geo hv _ s').e I x,(geo hv _ u').e J y) hy₀ hy₁ hz₀)
    simp only [disj_image,Finset.image_union,Finset.image_image]
    rfl
  face_face a b c d h₁ h₂ h₃ s I y := by
    apply upInj hv
    rw [cmpF,cmpF,cmpF,cmpF]
    exact lawFF A.identification a b c d h₁ h₂ h₃ _
  prod_face_left d e d' e' h₁ h₂ s u I J y := by
    rcases y with ⟨x,y⟩
    apply upInj hv
    rw [cmpP,cmpF,cmpF,cmpP]
    exact lawL A.identification d e d' e' h₁ h₂ _ _
  prod_face_right d e d' e' h₁ h₂ s u I J y := by
    rcases y with ⟨x,y⟩
    apply upInj hv
    rw [cmpP,cmpF,cmpF,cmpP]
    exact lawR A.identification d e d' e' h₁ h₂ _ _
  prod_assoc d₁ d₂ d₃ d₄ s t u I J K x y z := by
    apply upInj hv
    rw [cmpP,cmpP,cmpP,cmpP]
    exact lawA A.identification d₁ d₂ d₃ d₄ _ _ _

end ImplicitAtlas.Full.EQ.OpenCorner
end

noncomputable section
namespace ImplicitAtlas.Full.EQ
open OpenCorner

/-- The nonequivariant restriction of Definition 7.2.4 to a compatible family
of open thickenings on the first piece of (8.7.36). -/
theorem corner_atlas_open_restrict : CornerAtlasOpenRestrictStatement := by
  intro Z P H inst E A C B E0 i V hv
  refine ⟨smaller hv,ids hv,⟨⟨rfl,idx i,fun _ _ _ => ⟨rfl,HEq.rfl⟩,geo hv,?_,?_,?_,?_⟩⟩⟩
  · exact fun t s => ⟨dimEq i t s,(localAtlas i V hv t s).choose_spec.choose_spec.2.2⟩
  · exact fun t s u h I y hy =>
      ⟨upper hv t s u h hy,(ptElim (cmpR hv t s u h I y hy)).2.2⟩
  · exact fun d s I y => (ptElim (cmpF hv d s I y)).2.2
  · exact fun d s u I J x y => (ptElim (cmpP hv d s u I J x y)).2.2

end ImplicitAtlas.Full.EQ
end
