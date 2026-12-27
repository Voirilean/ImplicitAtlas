import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Ident

/-!
The `H`-action on the pulled back atlases (Pardon, arXiv:1309.2370v6, Definition 7.2.4,
equivariant case, and Remark 7.5.4), and the definition of the pullback equivariant corner atlas.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open FlowFactors ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-! ### Translation relations -/

theorem transSlot_one {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'}
    {act : ∀ z : Z'.cell 0, Q.gen z → Q.gen z} (hact : ∀ z p, act z p = p)
    {t t' : FlowTriple Q} {x : CornerSlot t} {x' : CornerSlot t'} (h : TransSlot act x x') :
    SlotSame x' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.symm, fun k l hkl => (h2 l k hkl.symm).symm,
    (h3.trans (congrArg (Sigma.mk x.p.1) (hact x.p.1 x.p.2))).symm,
    (h4.trans (congrArg (Sigma.mk x.q.1) (hact x.q.1 x.q.2))).symm⟩

theorem transSlot_mul {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'}
    {act₁ act₂ act₁₂ : ∀ z : Z'.cell 0, Q.gen z → Q.gen z}
    (hact : ∀ z p, act₁₂ z p = act₁ z (act₂ z p)) {t s t₁ t₂ : FlowTriple Q} {x : CornerSlot t}
    {z : CornerSlot s} {y₁ : CornerSlot t₁} {y₂ : CornerSlot t₂} (h₁₂ : TransSlot act₁₂ x y₁)
    (h₂ : TransSlot act₂ x z) (h₁ : TransSlot act₁ z y₂) : SlotSame y₁ y₂ := by
  refine ⟨(h₁.1.trans h₂.1).trans h₁₂.1.symm, fun k l hkl => ?_, ?_, ?_⟩
  · have hz : k.val < z.pos.m + 1 := by have := k.isLt; have := h₁.1; omega
    have hx : k.val < x.pos.m + 1 := by have := h₂.1; omega
    exact ((h₁.2.1 k ⟨k.val, hz⟩ rfl).trans (h₂.2.1 ⟨k.val, hz⟩ ⟨k.val, hx⟩ rfl)).trans
      (h₁₂.2.1 l ⟨k.val, hx⟩ hkl.symm).symm
  · refine h₁.2.2.1.trans ((congrArg (fun w : Q.total => (⟨w.1, act₁ w.1 w.2⟩ : Q.total))
      h₂.2.2.1).trans (Eq.trans ?_ h₁₂.2.2.1.symm))
    rw [hact]
  · refine h₁.2.2.2.trans ((congrArg (fun w : Q.total => (⟨w.1, act₁ w.1 w.2⟩ : Q.total))
      h₂.2.2.2).trans (Eq.trans ?_ h₁₂.2.2.2.symm))
    rw [hact]

theorem image_heq' {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'}
    {D : FlowCategoryDiagram Z' Q} {Abar : FlowTriple Q → Type} {t₁ t₂ : FlowTriple Q}
    (ht : t₁ = t₂) {s₁ : D.X.Strata t₁} {s₂ : D.X.Strata t₂} (hs : HEq s₁ s₂) {α : Type}
    (I : Finset α) (f₁ : α → cornerIndex D Abar t₁ s₁) (f₂ : α → cornerIndex D Abar t₂ s₂)
    (h1 : ∀ a, SlotSame (f₁ a).1.1 (f₂ a).1.1) (h2 : ∀ a, HEq (f₁ a).2 (f₂ a).2) :
    HEq (I.image f₁) (I.image f₂) := by
  subst ht
  exact image_heq (eq_of_heq hs) I f₁ f₂ (fun a => (h1 a).eq) h2

theorem snd_heq {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'} {D : FlowCategoryDiagram Z' Q}
    {Abar : FlowTriple Q → Type} {t : FlowTriple Q} {s : D.X.Strata t}
    {a b : cornerIndex D Abar t s} (h : a = b) : HEq a.2 b.2 := by
  subst h
  rfl

theorem faceDatum_ext {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'} {T X : FlowTriple Q}
    (d₁ d₂ : FaceDatum T X) (h : d₁.k.val = d₂.k.val) : d₁ = d₂ := by
  obtain ⟨k₁, _, _, _⟩ := d₁
  obtain ⟨k₂, _, _, _⟩ := d₂
  obtain rfl : k₁ = k₂ := Fin.ext h
  rfl

/-! ### `Ā` -/

def barAct' (g : H) (t : FlowTriple (Generators.pullback f P)) (a : index A f t) :
    index A f ((genAction E f).triple g t) :=
  cast (congrArg A.index (triple_along E f g t).symm) (A.barAct g (t.along f) a)

theorem barAct_heq (g : H) (t : FlowTriple (Generators.pullback f P)) (a : index A f t) :
    HEq (barAct' A f g t a) (A.barAct g (t.along f) a) :=
  cast_heq _ _

theorem barAct_base_congr (g : H) {t₁ t₂ : FlowTriple P} (ht : t₁ = t₂) {a : A.index t₁}
    {b : A.index t₂} (hab : HEq a b) : HEq (A.barAct g t₁ a) (A.barAct g t₂ b) := by
  subst ht
  rw [eq_of_heq hab]

theorem barAct'_congr (g : H) {t₁ t₂ : FlowTriple (Generators.pullback f P)} (ht : t₁ = t₂)
    {a : index A f t₁} {b : index A f t₂} (hab : HEq a b) :
    HEq (barAct' A f g t₁ a) (barAct' A f g t₂ b) := by
  subst ht
  rw [eq_of_heq hab]

theorem barAct'_one (t : FlowTriple (Generators.pullback f P)) (a : index A f t) :
    HEq (barAct' A f 1 t a) a :=
  (barAct_heq A f 1 t a).trans (A.barAct_one (t.along f) a)

theorem barAct'_mul (g h : H) (t : FlowTriple (Generators.pullback f P)) (a : index A f t) :
    HEq (barAct' A f (g * h) t a) (barAct' A f g _ (barAct' A f h t a)) :=
  (barAct_heq A f (g * h) t a).trans ((A.barAct_mul g h (t.along f) a).trans
    ((barAct_base_congr A g (triple_along E f h t).symm (barAct_heq A f h t a).symm).trans
      (barAct_heq A f g _ _).symm))

/-! ### The strata -/

include A in
theorem diagram_strataAct_translate (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) :
    IsTranslateStratum (diagram E f).gen g s.1 ((diagram E f).strataAct g s).1 := by
  have h1 : TransStratum (fun z p => E.gen.act z g p) (alongF f s.1)
      (E.strataAct g (kappa E f t s)).1 :=
    A.strataAct_translate g (t.along f) (kappa E f t s)
  have h2 := sameData_of_heq_strata E.X (triple_along E f g t).symm _ _
    (kappa_pullStrataAct E f g s).symm
  have h3 := h1.congr h2
  refine ⟨h3.1, h3.2.1, fun i j hij => ?_⟩
  have h4 : TransSlot (fun z p => E.gen.act z g p) (toSlot f (s.1.slot i))
      (toSlot f (((diagram E f).strataAct g s).1.slot j)) := by
    rw [← slot_alongF, ← slot_alongF]
    exact h3.2.2 i j hij
  exact transSlot_reflect f (actZ := fun z p => E.gen.act z g p)
    (actY := fun y p => (genAction E f).act y g p) (fun _ _ => rfl) (t := t)
    (t' := (genAction E f).triple g t) rfl HEq.rfl h4

include A in
theorem pullStrataAct_face (g : H) {T X : FlowTriple (Generators.pullback f P)}
    (d : FaceDatum T X)
    (d' : FaceDatum ((genAction E f).triple g T) ((genAction E f).triple g X))
    (hk : d'.k.val = d.k.val) (s : (diagram E f).X.Strata X) :
    (diagram E f).strataAct g (faceStratum (diagram E f).X d s) =
      faceStratum (diagram E f).X d' ((diagram E f).strataAct g s) :=
  translate_faceStratum (W := (diagram E f).X)
    (act := fun y p => (genAction E f).act y g p) d d' hk
    (fun s => (diagram E f).strataAct g s) (fun s => (diagram E f).strataAct g s)
    (fun s => diagram_strataAct_translate A f g _ s)
    (fun s => diagram_strataAct_translate A f g _ s) s

include A in
theorem pullStrataAct_prod (g : H) {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁)
    (d' : ProdDatum ((genAction E f).triple g T) ((genAction E f).triple g A₁)
      ((genAction E f).triple g B₁))
    (hk : d'.k.val = d.k.val) (a : (diagram E f).X.Strata A₁) (b : (diagram E f).X.Strata B₁) :
    (diagram E f).strataAct g (prodStratum (diagram E f).X d a b) =
      prodStratum (diagram E f).X d' ((diagram E f).strataAct g a)
        ((diagram E f).strataAct g b) :=
  translate_prodStratum (W := (diagram E f).X)
    (act := fun y p => (genAction E f).act y g p) d d' hk
    (fun s => (diagram E f).strataAct g s) (fun s => (diagram E f).strataAct g s)
    (fun s => (diagram E f).strataAct g s)
    (fun s => diagram_strataAct_translate A f g _ s)
    (fun s => diagram_strataAct_translate A f g _ s)
    (fun s => diagram_strataAct_translate A f g _ s) a b

/-! ### The index sets -/

def idxCast {T T' : FlowTriple P} (ht : T = T') {s : E.X.Strata T} {s' : E.X.Strata T'}
    (hs : HEq s s') (a : cornerIndex E.toFlowCategoryDiagram A.index T s) :
    cornerIndex E.toFlowCategoryDiagram A.index T' s' := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact a

theorem idxCast_same {T T' : FlowTriple P} (ht : T = T') {s : E.X.Strata T}
    {s' : E.X.Strata T'} (hs : HEq s s')
    (a : cornerIndex E.toFlowCategoryDiagram A.index T s) :
    SlotSame a.1.1 (idxCast A ht hs a).1.1 := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact SlotSame.refl _

theorem idxCast_heq {T T' : FlowTriple P} (ht : T = T') {s : E.X.Strata T}
    {s' : E.X.Strata T'} (hs : HEq s s')
    (a : cornerIndex E.toFlowCategoryDiagram A.index T s) :
    HEq (idxCast A ht hs a).2 a.2 := by
  subst ht
  obtain rfl := eq_of_heq hs
  rfl

def liftAt (g : H) (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (a : cornerIndex E.toFlowCategoryDiagram A.index (t.along f) (kappa E f t s)) :
    cornerIndex E.toFlowCategoryDiagram A.index (((genAction E f).triple g t).along f)
      (kappa E f ((genAction E f).triple g t) ((diagram E f).strataAct g s)) :=
  idxCast A (triple_along E f g t).symm (kappa_pullStrataAct E f g s).symm
    (A.lift g (t.along f) (kappa E f t s) a)

def lift' (g : H) (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) ((genAction E f).triple g t)
      ((diagram E f).strataAct g s) :=
  (idxEquiv A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)).symm
    (liftAt A f g t s (idxEquiv A f t s a))

theorem idx_lift (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    idxEquiv A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)
        (lift' A f g t s a) =
      liftAt A f g t s (idxEquiv A f t s a) :=
  Equiv.apply_symm_apply _ _

theorem lift_spec1 (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    TransSlot (fun z p => (genAction E f).act z g p) a.1.1 (lift' A f g t s a).1.1 := by
  have h : TransSlot (fun z p => E.gen.act z g p) (idxEquiv A f t s a).1.1
      (A.lift g (t.along f) (kappa E f t s) (idxEquiv A f t s a)).1.1 :=
    (A.lift_spec g (t.along f) (kappa E f t s) (idxEquiv A f t s a)).1
  have h' := TransSlot.congr (act := fun z p => E.gen.act z g p) h (SlotSame.refl _)
    (idxCast_same A (triple_along E f g t).symm (kappa_pullStrataAct E f g s).symm _)
  have e : toSlot f (lift' A f g t s a).1.1 = (liftAt A f g t s (idxEquiv A f t s a)).1.1 :=
    congrArg (fun c => c.1.1) (idx_lift A f g t s a)
  have h'' : TransSlot (fun z p => E.gen.act z g p) (toSlot f a.1.1)
      (toSlot f (lift' A f g t s a).1.1) := by
    rw [e]
    exact h'
  exact transSlot_reflect f (actZ := fun z p => E.gen.act z g p)
    (actY := fun y p => (genAction E f).act y g p) (fun _ _ => rfl) (t := t)
    (t' := (genAction E f).triple g t) rfl HEq.rfl h''

theorem lift_spec2 (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    HEq (lift' A f g t s a).2 (barAct' A f g a.1.1.triple a.2) :=
  (idxEquiv_heq _ _ _ _ _).symm.trans
    ((snd_heq (idx_lift A f g t s a)).trans
      ((idxCast_heq _ _ _ _).trans
        ((A.lift_spec g (t.along f) (kappa E f t s) (idxEquiv A f t s a)).2.trans
          ((barAct_base_congr A g (toSlot_triple f a.1.1) (idxEquiv_heq _ _ _ _ _)).trans
            (barAct_heq A f g a.1.1.triple a.2).symm))))

theorem lift_image_heq (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s)) :
    HEq ((I.image (idxEquiv A f t s)).image (A.lift g (t.along f) (kappa E f t s)))
      ((I.image (lift' A f g t s)).image
        (idxEquiv A f ((genAction E f).triple g t) ((diagram E f).strataAct g s))) := by
  have h : (I.image (idxEquiv A f t s)).image (liftAt A f g t s) =
      (I.image (lift' A f g t s)).image
        (idxEquiv A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => (idx_lift A f g t s a).symm
  refine HEq.trans ?_ (heq_of_eq h)
  exact image_heq' (triple_along E f g t).symm (kappa_pullStrataAct E f g s).symm _ _ _
    (fun a => idxCast_same A _ _ _) (fun a => (idxCast_heq A _ _ _).symm)

theorem act_image_eq (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s)) :
    (I.image (idxEquiv A f t s)).image (liftAt A f g t s) =
      (I.image (lift' A f g t s)).image
        (idxEquiv A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => (idx_lift A f g t s a).symm

/-! ### The action of `A` with a named target -/

def chartActAt (g : H) (t₀ : FlowTriple P) (s₀ : E.X.Strata t₀) (t₂ : FlowTriple P)
    (s₂ : E.X.Strata t₂) (ht : E.gen.triple g t₀ = t₂) (hs : HEq (E.strataAct g s₀) s₂)
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₀ s₀)) :
    (A.atlas t₀ s₀).atlas.charts.space J ≃ₜ
      (A.atlas t₂ s₂).atlas.charts.space
        (J.image (fun a => idxCast A ht hs (A.lift g t₀ s₀ a))) := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact A.chartAct g t₀ s₀ J

theorem chartActAt_heq (g : H) (t₀ : FlowTriple P) (s₀ : E.X.Strata t₀) (t₂ : FlowTriple P)
    (s₂ : E.X.Strata t₂) (ht : E.gen.triple g t₀ = t₂) (hs : HEq (E.strataAct g s₀) s₂)
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₀ s₀))
    (y : (A.atlas t₀ s₀).atlas.charts.space J) :
    HEq (chartActAt A g t₀ s₀ t₂ s₂ ht hs J y) (A.chartAct g t₀ s₀ J y) := by
  subst ht
  obtain rfl := eq_of_heq hs
  rfl

theorem chartActAt_isRestriction (g : H) (t₀ : FlowTriple P) (s₀ : E.X.Strata t₀)
    (t₂ : FlowTriple P) (s₂ : E.X.Strata t₂) (ht : E.gen.triple g t₀ = t₂)
    (hs : HEq (E.strataAct g s₀) s₂) :
    IsRestriction (A.atlas t₀ s₀).atlas.toPre (A.atlas t₂ s₂).atlas.toPre
      (fun a => idxCast A ht hs (A.lift g t₀ s₀ a))
      (fun x y => HEq y.1 (E.act g t₀ x.1)) (chartActAt A g t₀ s₀ t₂ s₂ ht hs) := by
  subst ht
  obtain rfl := eq_of_heq hs
  have e : (fun (x : CornerSpace E.toFlowCategoryDiagram t₀ s₀)
      (y : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t₀) (E.strataAct g s₀)) =>
        HEq y.1 (E.act g t₀ x.1)) = fun x y => y.1 = E.act g t₀ x.1 := by
    funext x y
    exact propext heq_iff_eq
  rw [e]
  exact A.chartAct_isRestriction g t₀ s₀

theorem chartActAt_level (g : H) (t₀ : FlowTriple P) (s₀ : E.X.Strata t₀) (t₂ : FlowTriple P)
    (s₂ : E.X.Strata t₂) (ht : E.gen.triple g t₀ = t₂) (hs : HEq (E.strataAct g s₀) s₂)
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₀ s₀))
    (y : (A.atlas t₀ s₀).atlas.charts.space J) :
    HEq ((A.atlas t₂ s₂).chartLevel _ (chartActAt A g t₀ s₀ t₂ s₂ ht hs J y)).1
      (E.strataAct g ((A.atlas t₀ s₀).chartLevel J y).1) := by
  subst ht
  obtain rfl := eq_of_heq hs
  exact heq_of_eq (A.chartAct_level g t₀ s₀ J y)

theorem chartAct_congr (g : H) {t₁ t₂ : FlowTriple P} (ht : t₁ = t₂) {s₁ : E.X.Strata t₁}
    {s₂ : E.X.Strata t₂} (hs : HEq s₁ s₂)
    {J₁ : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₁ s₁)}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₂ s₂)} (hJ : HEq J₁ J₂)
    {u : (A.atlas t₁ s₁).atlas.charts.space J₁} {v : (A.atlas t₂ s₂).atlas.charts.space J₂}
    (huv : HEq u v) : HEq (A.chartAct g t₁ s₁ J₁ u) (A.chartAct g t₂ s₂ J₂ v) := by
  subst ht
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq huv
  rfl

theorem restr_congr' {t t₂ : FlowTriple P} (ht : t = t₂) {s s' : E.X.Strata t}
    {s₂ s₂' : E.X.Strata t₂} (hs : HEq s s₂) (hs' : HEq s' s₂') (h : s ≤ s') (h₂ : s₂ ≤ s₂')
    {J : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s')}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index t₂ s₂')} (hJ : HEq J J₂)
    {u : (A.atlas t s').atlas.charts.space J} {v : (A.atlas t₂ s₂').atlas.charts.space J₂}
    (huv : HEq u v) (hu : (A.atlas t s').chartLevel J u ≤ ⟨s, h⟩)
    (hv : (A.atlas t₂ s₂').chartLevel J₂ v ≤ ⟨s₂, h₂⟩) :
    HEq (A.identification.restr t s s' h J ⟨u, hu⟩)
      (A.identification.restr t₂ s₂ s₂' h₂ J₂ ⟨v, hv⟩) := by
  subst ht
  exact restr_congr A t (eq_of_heq hs) (eq_of_heq hs') h h₂ hJ huv hu hv

theorem face_congr' {T₁ X₁ T₂ X₂ : FlowTriple P} (hT : T₁ = T₂) (hX : X₁ = X₂)
    (d₁ : FaceDatum T₁ X₁) (d₂ : FaceDatum T₂ X₂) (hk : d₁.k.val = d₂.k.val)
    {s₁ : E.X.Strata X₁} {s₂ : E.X.Strata X₂} (hs : HEq s₁ s₂)
    {J₁ : Finset (cornerIndex E.toFlowCategoryDiagram A.index X₁ s₁)}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index X₂ s₂)} (hJ : HEq J₁ J₂)
    {u : (A.atlas X₁ s₁).atlas.charts.space J₁} {v : (A.atlas X₂ s₂).atlas.charts.space J₂}
    (huv : HEq u v) :
    HEq (A.identification.face d₁ s₁ J₁ u) (A.identification.face d₂ s₂ J₂ v) := by
  subst hT hX
  obtain rfl : d₁ = d₂ := faceDatum_ext d₁ d₂ hk
  exact face_congr A d₁ (eq_of_heq hs) hJ huv

theorem prod_congr' {T₁ A₁ B₁ T₂ A₂ B₂ : FlowTriple P} (hT : T₁ = T₂) (hA : A₁ = A₂)
    (hB : B₁ = B₂) (d₁ : ProdDatum T₁ A₁ B₁) (d₂ : ProdDatum T₂ A₂ B₂)
    {sA₁ : E.X.Strata A₁} {sA₂ : E.X.Strata A₂} (hsA : HEq sA₁ sA₂) {sB₁ : E.X.Strata B₁}
    {sB₂ : E.X.Strata B₂} (hsB : HEq sB₁ sB₂)
    {I₁ : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA₁)}
    {I₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₂ sA₂)} (hI : HEq I₁ I₂)
    {J₁ : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB₁)}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₂ sB₂)} (hJ : HEq J₁ J₂)
    {u₁ : (A.atlas A₁ sA₁).atlas.charts.space I₁}
    {u₂ : (A.atlas A₂ sA₂).atlas.charts.space I₂} (hu : HEq u₁ u₂)
    {v₁ : (A.atlas B₁ sB₁).atlas.charts.space J₁}
    {v₂ : (A.atlas B₂ sB₂).atlas.charts.space J₂} (hv : HEq v₁ v₂) :
    HEq (A.identification.prod d₁ sA₁ sB₁ I₁ J₁ (u₁, v₁))
      (A.identification.prod d₂ sA₂ sB₂ I₂ J₂ (u₂, v₂)) := by
  subst hT hA hB
  obtain rfl : d₁ = d₂ := ProdDatum.eq_of d₁ d₂
  exact prod_congr A d₁ (eq_of_heq hsA) (eq_of_heq hsB) hI hJ hu hv

theorem gen_act_congr (g : H) {z z' : Z.cell 0} (h : z = z') {p : P.gen z} {p' : P.gen z'}
    (hp : HEq p p') : HEq (E.gen.act z g p) (E.gen.act z' g p') := by
  subst h
  rw [eq_of_heq hp]

/-! ### The action on the thickenings -/

def chartAct' (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s)) :
    (chartAtlas A f t s).atlas.charts.space I ≃ₜ
      (chartAtlas A f ((genAction E f).triple g t)
        ((diagram E f).strataAct g s)).atlas.charts.space (I.image (lift' A f g t s)) :=
  (chartSpace A f t s I).trans
    ((chartActAt A g (t.along f) (kappa E f t s) _ _ (triple_along E f g t).symm
        (kappa_pullStrataAct E f g s).symm (I.image (idxEquiv A f t s))).trans
      ((spaceCongr (A.atlas (((genAction E f).triple g t).along f)
          (kappa E f ((genAction E f).triple g t)
            ((diagram E f).strataAct g s))).atlas.charts (act_image_eq A f g t s I)).trans
        (chartSpace A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)
          (I.image (lift' A f g t s))).symm))

theorem chartAct_heqAt (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    HEq (chartSpace A f ((genAction E f).triple g t) ((diagram E f).strataAct g s) _
        (chartAct' A f g t s I y))
      (chartActAt A g (t.along f) (kappa E f t s) _ _ (triple_along E f g t).symm
        (kappa_pullStrataAct E f g s).symm (I.image (idxEquiv A f t s))
        (chartSpace A f t s I y)) := by
  unfold chartAct'
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact spaceCongr_heq _ _ _

theorem chartAct_heq (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    HEq (chartSpace A f ((genAction E f).triple g t) ((diagram E f).strataAct g s) _
        (chartAct' A f g t s I y))
      (A.chartAct g (t.along f) (kappa E f t s) (I.image (idxEquiv A f t s))
        (chartSpace A f t s I y)) :=
  (chartAct_heqAt A f g t s I y).trans (chartActAt_heq _ _ _ _ _ _ _ _ _ _)

theorem chartAct'_isRestriction (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) :
    IsRestriction (chartAtlas A f t s).atlas.toPre
      (chartAtlas A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)).atlas.toPre
      (lift' A f g t s) (fun x y => y.1 = (diagram E f).act g t x.1) (chartAct' A f g t s) := by
  refine isRestriction_sandwich (cornerHomeo E f t s).toEquiv
    (cornerHomeo E f ((genAction E f).triple g t) ((diagram E f).strataAct g s)).toEquiv
    (chartSpace_isRestriction A f t s)
    (chartSpace_isRestriction A f ((genAction E f).triple g t) ((diagram E f).strataAct g s))
    (chartActAt_isRestriction A g (t.along f) (kappa E f t s) _ _ (triple_along E f g t).symm
      (kappa_pullStrataAct E f g s).symm)
    (fun i => idx_lift A f g t s i) (fun I y => chartAct_heqAt A f g t s I y) (fun x y => ?_)
  constructor
  · intro h
    exact (heq_of_eq h).trans (pullAct_heq E f g t x.1)
  · intro h
    exact eq_of_heq (h.trans (pullAct_heq E f g t x.1).symm)

theorem chartAct'_level (g : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    ((chartAtlas A f ((genAction E f).triple g t)
        ((diagram E f).strataAct g s)).chartLevel _ (chartAct' A f g t s I y)).1 =
      (diagram E f).strataAct g ((chartAtlas A f t s).chartLevel I y).1 := by
  apply (kappa E f ((genAction E f).triple g t)).injective
  refine eq_of_heq ?_
  have h1 := (chartSpace_level_val A f ((genAction E f).triple g t)
      ((diagram E f).strataAct g s) _ (chartAct' A f g t s I y)).symm.trans
    (congrArg Subtype.val (_root_.ImplicitAtlas.Full.FA.ResolutionPullback.level_congr
      (A.atlas (((genAction E f).triple g t).along f)
        (kappa E f ((genAction E f).triple g t) ((diagram E f).strataAct g s))).atlas.charts
      (fun J z => (A.atlas (((genAction E f).triple g t).along f)
        (kappa E f ((genAction E f).triple g t)
          ((diagram E f).strataAct g s))).chartLevel J z)
      (act_image_eq A f g t s I).symm (chartAct_heqAt A f g t s I y)))
  refine (heq_of_eq h1).trans ((chartActAt_level A _ _ _ _ _ _ _ _ _).trans ?_)
  rw [chartSpace_level_val]
  exact (kappa_pullStrataAct E f g _).symm

theorem heq_of_chartSpace' {t₁ t₂ : FlowTriple (Generators.pullback f P)} (ht : t₁ = t₂)
    {s₁ : (diagram E f).X.Strata t₁} {s₂ : (diagram E f).X.Strata t₂} (hs : HEq s₁ s₂)
    {I₁ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t₁ s₁)}
    {I₂ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t₂ s₂)}
    (hI : HEq I₁ I₂) {u : (chartAtlas A f t₁ s₁).atlas.charts.space I₁}
    {v : (chartAtlas A f t₂ s₂).atlas.charts.space I₂}
    (h : HEq (chartSpace A f t₁ s₁ I₁ u) (chartSpace A f t₂ s₂ I₂ v)) : HEq u v := by
  subst ht
  exact heq_of_chartSpace A f t₁ (eq_of_heq hs) hI h

theorem chartAct'_one (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) : HEq (chartAct' A f 1 t s I y) y := by
  have ht : (genAction E f).triple 1 t = t := (genAction E f).triple_one t
  have hs : HEq ((diagram E f).strataAct 1 s) s :=
    (heq_of_eq ((diagram E f).strataAct_one s)).trans (cast_heq _ _)
  refine heq_of_chartSpace' A f ht hs ?_ ?_
  · refine (image_heq' ht hs I (lift' A f 1 t s) id (fun a => ?_) (fun a => ?_)).trans
      (heq_of_eq Finset.image_id)
    · exact transSlot_one (fun z p => (genAction E f).act_one z p) (lift_spec1 A f 1 t s a)
    · exact (lift_spec2 A f 1 t s a).trans (barAct'_one A f _ _)
  · exact (chartAct_heq A f 1 t s I y).trans (A.chartAct_one _ _ _ _)

theorem chartAct'_mul (g h : H) (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    HEq (chartAct' A f (g * h) t s I y)
      (chartAct' A f g _ _ _ (chartAct' A f h t s I y)) := by
  have ht : (genAction E f).triple (g * h) t =
      (genAction E f).triple g ((genAction E f).triple h t) := (genAction E f).triple_mul g h t
  have hs : HEq ((diagram E f).strataAct (g * h) s)
      ((diagram E f).strataAct g ((diagram E f).strataAct h s)) :=
    (heq_of_eq ((diagram E f).strataAct_mul g h s)).trans (cast_heq _ _)
  refine heq_of_chartSpace' A f ht hs ?_ ?_
  · rw [Finset.image_image]
    refine image_heq' ht hs I _ _ (fun a => ?_) (fun a => ?_)
    · exact transSlot_mul (fun z p => (genAction E f).act_mul z g h p)
        (lift_spec1 A f (g * h) t s a) (lift_spec1 A f h t s a)
        (lift_spec1 A f g _ _ (lift' A f h t s a))
    · have ht' : (genAction E f).triple h a.1.1.triple = (lift' A f h t s a).1.1.triple := by
        have k := lift_spec1 A f h t s a
        obtain ⟨k1, k2, k3, k4⟩ := k
        apply FlowTriple.ext_total
        · have e : (lift' A f h t s a).1.1.pos = a.1.1.pos :=
            factorPos_ext k1 fun i j hij => Fin.ext (k2 i j hij)
          show Sigma.mk a.1.1.pos.m (a.1.1.pos.face t.σ) =
            ⟨(lift' A f h t s a).1.1.pos.m, (lift' A f h t s a).1.1.pos.face t.σ⟩
          rw [e]
        · exact (act_total (genAction E f) h (CornerSlot.triple_p_total _)).trans
            (k3.symm.trans (CornerSlot.triple_p_total _).symm)
        · exact (act_total (genAction E f) h (CornerSlot.triple_q_total _)).trans
            (k4.symm.trans (CornerSlot.triple_q_total _).symm)
      exact (lift_spec2 A f (g * h) t s a).trans ((barAct'_mul A f g h _ _).trans
        ((barAct'_congr A f g ht' (lift_spec2 A f h t s a).symm).trans
          (lift_spec2 A f g _ _ (lift' A f h t s a)).symm))
  · exact (chartAct_heq A f (g * h) t s I y).trans ((A.chartAct_mul g h _ _ _ _).trans
      ((chartAct_congr A g (triple_along E f h t).symm (kappa_pullStrataAct E f h s).symm
        (lift_image_heq A f h t s I) (chartAct_heq A f h t s I y).symm).trans
      (chartAct_heq A f g _ _ _ _).symm))

theorem chartAct'_restr (g : H) (t : FlowTriple (Generators.pullback f P))
    (s s' : (diagram E f).X.Strata t) (h : s ≤ s')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s'))
    (y : (chartAtlas A f t s').atlas.charts.space I)
    (hy : (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩)
    (hz : (chartAtlas A f ((genAction E f).triple g t)
        ((diagram E f).strataAct g s')).chartLevel _ (chartAct' A f g t s' I y) ≤
      ⟨(diagram E f).strataAct g s, (diagram E f).strataAct_mono g h⟩) :
    HEq (chartAct' A f g t s _ (restrChart A f t s s' h I ⟨y, hy⟩))
      (restrChart A f ((genAction E f).triple g t) ((diagram E f).strataAct g s)
        ((diagram E f).strataAct g s') ((diagram E f).strataAct_mono g h) _
        ⟨chartAct' A f g t s' I y, hz⟩) := by
  have hy' := (restr_level_iff A f t s s' h I y).1 hy
  have hz' : (A.atlas (E.gen.triple g (t.along f))
        (E.strataAct g (kappa E f t s'))).chartLevel _
      (A.chartAct g (t.along f) (kappa E f t s') (I.image (idxEquiv A f t s'))
        (chartSpace A f t s' I y)) ≤
      ⟨E.strataAct g (kappa E f t s), E.strataAct_mono g ((kappa E f t).monotone h)⟩ :=
    le_of_eq_of_le (α := E.X.Strata (E.gen.triple g (t.along f)))
      (A.chartAct_level g (t.along f) (kappa E f t s') _ (chartSpace A f t s' I y))
      (E.strataAct_mono g hy')
  refine heq_of_chartSpace A f _ rfl (heq_of_eq ?_) ?_
  · rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => cornerIndex_ext _ _
      ((lift_spec1 A f g t s _).unique (lift_spec1 A f g t s' a))
      ((lift_spec2 A f g t s _).trans (lift_spec2 A f g t s' a).symm)
  refine (chartAct_heq A f g t s _ _).trans ((chartAct_congr A g rfl HEq.rfl
    (heq_of_eq (restr_image_eq A f t s s' h I).symm)
    (restrChart_heq A f t s s' h I ⟨y, hy⟩)).trans
    ((A.chartAct_restr g (t.along f) (kappa E f t s) (kappa E f t s')
      ((kappa E f t).monotone h) _ (chartSpace A f t s' I y) hy' hz').trans
    (HEq.trans ?_ (restrChart_heq A f _ _ _ _ _ _).symm)))
  exact restr_congr' A (triple_along E f g t).symm (kappa_pullStrataAct E f g s).symm
    (kappa_pullStrataAct E f g s').symm _ _ (lift_image_heq A f g t s' I)
    (chartAct_heq A f g t s' I y).symm _ _

theorem chartAct'_face (g : H) (T X : FlowTriple (Generators.pullback f P))
    (d : FaceDatum T X)
    (d' : FaceDatum ((genAction E f).triple g T) ((genAction E f).triple g X))
    (hk : d'.k.val = d.k.val) (s : (diagram E f).X.Strata X)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s))
    (y : (chartAtlas A f X s).atlas.charts.space I) :
    HEq (chartAct' A f g T _ _ (faceChart A f d s I y))
      (faceChart A f d' _ _ (chartAct' A f g X s I y)) := by
  have hs := pullStrataAct_face A f g d d' hk s
  obtain ⟨d₃, hk₃⟩ : ∃ d₃ : FaceDatum (E.gen.triple g (T.along f))
      (E.gen.triple g (X.along f)), d₃.k.val = (d'.along f).k.val := by
    have key : ∀ (T₂ X₂ : FlowTriple P), ((genAction E f).triple g T).along f = T₂ →
        ((genAction E f).triple g X).along f = X₂ →
        ∃ d₃ : FaceDatum T₂ X₂, d₃.k.val = (d'.along f).k.val := by
      rintro _ _ rfl rfl
      exact ⟨d'.along f, rfl⟩
    exact key _ _ (triple_along E f g T) (triple_along E f g X)
  have hJ₁ : HEq ((I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s)).image
        (idxEquiv A f T (faceStratum (diagram E f).X d s)))
      ((I.image (idxEquiv A f X s)).image
        (faceIdx (D := E.toFlowCategoryDiagram) A.index (d.along f) (kappa E f X s))) := by
    rw [Finset.image_image, Finset.image_image]
    exact image_heq (kappa_faceStratum (E := E) f d s) I _ _
      (fun x => toSlot_ofFace f d x.1.1)
      (fun x => (idx_faceIdx_heq A f d s x).trans
        ((idxEquiv_heq A f X s x).symm.trans (cast_heq _ _).symm))
  refine heq_of_chartSpace A f _ hs ?_ ?_
  · rw [Finset.image_image, Finset.image_image]
    exact image_heq hs I _ _
      (fun a => (lift_spec1 A f g T _ _).unique
        ((lift_spec1 A f g X s a).ofFace d d' hk))
      (fun a => (lift_spec2 A f g T _ _).trans
        ((barAct'_congr A f g (a.1.1.triple_ofFace d) (cast_heq _ _)).trans
          ((lift_spec2 A f g X s a).symm.trans (cast_heq _ _).symm)))
  exact (chartAct_heq A f g T _ _ _).trans
    ((chartAct_congr A g rfl (heq_of_eq (kappa_faceStratum (E := E) f d s)) hJ₁
      (faceChart_heq' A f d s I y)).trans
    ((A.chartAct_face g (T.along f) (X.along f) (d.along f) d₃ (hk₃.trans hk)
      (kappa E f X s) _ (chartSpace A f X s I y)).trans
    ((face_congr' A (triple_along E f g T).symm (triple_along E f g X).symm d₃ (d'.along f) hk₃
      (kappa_pullStrataAct E f g s).symm (lift_image_heq A f g X s I)
      (chartAct_heq A f g X s I y).symm).trans
    (faceChart_heq' A f d' _ _ _).symm)))

theorem chartAct'_prod (g : H) (T A₁ B₁ : FlowTriple (Generators.pullback f P))
    (d : ProdDatum T A₁ B₁)
    (d' : ProdDatum ((genAction E f).triple g T) ((genAction E f).triple g A₁)
      ((genAction E f).triple g B₁))
    (hk : d'.k.val = d.k.val) (hq : HEq d'.q ((genAction E f).act _ g d.q))
    (sA : (diagram E f).X.Strata A₁) (sB : (diagram E f).X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (y : (chartAtlas A f A₁ sA).atlas.charts.space I ×
      (chartAtlas A f B₁ sB).atlas.charts.space J) :
    HEq (chartAct' A f g T _ _ (prodChart A f d sA sB I J y))
      (prodChart A f d' _ _ _ _
        (chartAct' A f g A₁ sA I y.1, chartAct' A f g B₁ sB J y.2)) := by
  have hs := pullStrataAct_prod A f g d d' hk sA sB
  obtain ⟨d₃, hk₃, hq₃⟩ : ∃ d₃ : ProdDatum (E.gen.triple g (T.along f))
      (E.gen.triple g (A₁.along f)) (E.gen.triple g (B₁.along f)),
      d₃.k.val = (d'.along f).k.val ∧ HEq d₃.q (d'.along f).q := by
    have key : ∀ (T₂ A₂ B₂ : FlowTriple P), ((genAction E f).triple g T).along f = T₂ →
        ((genAction E f).triple g A₁).along f = A₂ →
        ((genAction E f).triple g B₁).along f = B₂ →
        ∃ d₃ : ProdDatum T₂ A₂ B₂, d₃.k.val = (d'.along f).k.val ∧
          HEq d₃.q (d'.along f).q := by
      rintro _ _ _ rfl rfl rfl
      exact ⟨d'.along f, rfl, HEq.rfl⟩
    exact key _ _ _ (triple_along E f g T) (triple_along E f g A₁) (triple_along E f g B₁)
  have hq' : HEq d₃.q (E.gen.act _ g (d.along f).q) :=
    hq₃.trans ((cast_heq _ _).trans (hq.trans
      (gen_act_congr (E := E) g (f.vertexAt_comm T.σ d.k) (cast_heq _ _).symm)))
  have hJ₁ : HEq (((I.disjSum J).image
          (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB)).image
        (idxEquiv A f T (prodStratum (diagram E f).X d sA sB)))
      (((I.image (idxEquiv A f A₁ sA)).disjSum (J.image (idxEquiv A f B₁ sB))).image
        (prodIdx (D := E.toFlowCategoryDiagram) A.index (d.along f) (kappa E f A₁ sA)
          (kappa E f B₁ sB))) := by
    rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq (kappa_prodStratum (E := E) f d sA sB) (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact toSlot_ofLeft f d a.1.1
      · exact toSlot_ofRight f d b.1.1
    · rintro (a | b)
      · exact (idx_prodIdx_inl_heq A f d sA sB a).trans
          ((idxEquiv_heq A f A₁ sA a).symm.trans (cast_heq _ _).symm)
      · exact (idx_prodIdx_inr_heq A f d sA sB b).trans
          ((idxEquiv_heq A f B₁ sB b).symm.trans (cast_heq _ _).symm)
  refine heq_of_chartSpace A f _ hs ?_ ?_
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq hs (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact (lift_spec1 A f g T _ _).unique ((lift_spec1 A f g A₁ sA a).ofLeft d d')
      · exact (lift_spec1 A f g T _ _).unique ((lift_spec1 A f g B₁ sB b).ofRight d d' hk)
    · rintro (a | b)
      · exact (lift_spec2 A f g T _ _).trans
          ((barAct'_congr A f g (a.1.1.triple_ofLeft d) (cast_heq _ _)).trans
            ((lift_spec2 A f g A₁ sA a).symm.trans (cast_heq _ _).symm))
      · exact (lift_spec2 A f g T _ _).trans
          ((barAct'_congr A f g (b.1.1.triple_ofRight d) (cast_heq _ _)).trans
            ((lift_spec2 A f g B₁ sB b).symm.trans (cast_heq _ _).symm))
  exact (chartAct_heq A f g T _ _ _).trans
    ((chartAct_congr A g rfl (heq_of_eq (kappa_prodStratum (E := E) f d sA sB)) hJ₁
      (prodChart_heq' A f d sA sB I J y)).trans
    ((A.chartAct_prod g (T.along f) (A₁.along f) (B₁.along f) (d.along f) d₃ (hk₃.trans hk) hq'
      (kappa E f A₁ sA) (kappa E f B₁ sB) _ _
      (chartSpace A f A₁ sA I y.1, chartSpace A f B₁ sB J y.2)).trans
    ((prod_congr' A (triple_along E f g T).symm (triple_along E f g A₁).symm
      (triple_along E f g B₁).symm d₃ (d'.along f) (kappa_pullStrataAct E f g sA).symm
      (kappa_pullStrataAct E f g sB).symm (lift_image_heq A f g A₁ sA I)
      (lift_image_heq A f g B₁ sB J) (chartAct_heq A f g A₁ sA I y.1).symm
      (chartAct_heq A f g B₁ sB J y.2).symm).trans
    (prodChart_heq' A f d' _ _ _ _ (_, _)).symm)))

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open Atlas Diagram

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- The pullback `f*A` of an equivariant corner atlas (Pardon, Remark 7.5.4). -/
def atlas : EquivariantCornerAtlas (diagram E f) where
  toCornerAtlas := cornerAtlas A f
  identification := identification A f
  barAct := barAct' A f
  barAct_one := barAct'_one A f
  barAct_mul := barAct'_mul A f
  strataAct_translate := diagram_strataAct_translate A f
  lift := lift' A f
  lift_spec := fun g t s a => ⟨lift_spec1 A f g t s a, lift_spec2 A f g t s a⟩
  chartAct := chartAct' A f
  chartAct_isRestriction := chartAct'_isRestriction A f
  chartAct_level := fun g t s I y => chartAct'_level A f g t s I y
  chartAct_one := fun t s I y => chartAct'_one A f t s I y
  chartAct_mul := fun g h t s I y => chartAct'_mul A f g h t s I y
  chartAct_restr := fun g t s s' h I y hy hz => chartAct'_restr A f g t s s' h I y hy hz
  chartAct_face := fun g T X d d' hk s I y => chartAct'_face A f g T X d d' hk s I y
  chartAct_prod := fun g T A' B d d' hk hq sA sB I J y =>
    chartAct'_prod A f g T A' B d d' hk hq sA sB I J y

end ImplicitAtlas.Full.FA.ResolutionPullback

end
