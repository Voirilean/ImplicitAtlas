import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Strata

/-!
The identifications (i)–(iii) of the pulled back atlases (Pardon, arXiv:1309.2370v6,
Definition 7.2.4 and Remark 7.5.4): those of `A`, conjugated by `chartSpace`.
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

theorem cornerIndex_ext {Z' : SemiBase.{0}} {P' : Generators.{0, 0} Z'}
    {D : FlowCategoryDiagram Z' P'} {Abar : FlowTriple P' → Type} {t : FlowTriple P'}
    {s : D.X.Strata t} (a b : cornerIndex D Abar t s) (h1 : a.1.1 = b.1.1)
    (h2 : HEq a.2 b.2) : a = b := by
  obtain ⟨⟨x, hx⟩, u⟩ := a
  obtain ⟨⟨y, hy⟩, v⟩ := b
  change x = y at h1
  subst h1
  obtain rfl := eq_of_heq h2
  rfl

theorem image_heq {Z' : SemiBase.{0}} {P' : Generators.{0, 0} Z'}
    {D : FlowCategoryDiagram Z' P'} {Abar : FlowTriple P' → Type} {t : FlowTriple P'}
    {s₁ s₂ : D.X.Strata t} (hs : s₁ = s₂) {α : Type} (I : Finset α)
    (f₁ : α → cornerIndex D Abar t s₁) (f₂ : α → cornerIndex D Abar t s₂)
    (h1 : ∀ a, (f₁ a).1.1 = (f₂ a).1.1) (h2 : ∀ a, HEq (f₁ a).2 (f₂ a).2) :
    HEq (I.image f₁) (I.image f₂) := by
  subst hs
  exact heq_of_eq (Finset.image_congr fun a _ => cornerIndex_ext _ _ (h1 a) (h2 a))

/-! ### Slot identities -/

section Slot

variable {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'}

theorem ofFace_ofFace {T X Y' V : FlowTriple Q} (a : FaceDatum T X) (b : FaceDatum T Y')
    (c : FaceDatum X V) (e : FaceDatum Y' V) (h1 : a.k.val < b.k.val)
    (h2 : c.k.val = b.k.val - 1) (h3 : e.k.val = a.k.val) (x : CornerSlot V) :
    (x.ofFace c).ofFace a = (x.ofFace e).ofFace b := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofFace_m] at this
      exact this
    have hke : k.val < (x.ofFace e).pos.m + 1 := by simpa only [ofFace_m] using hk
    have hlc : l.val < (x.ofFace c).pos.m + 1 := by
      have := l.isLt
      simp only [ofFace_m] at this ⊢
      exact this
    rw [ofFace_shift b (x.ofFace e) k ⟨k.val, hke⟩ rfl,
      ofFace_shift e x ⟨k.val, hke⟩ ⟨k.val, hk⟩ rfl,
      ofFace_shift a (x.ofFace c) l ⟨l.val, hlc⟩ rfl,
      ofFace_shift c x ⟨l.val, hlc⟩ ⟨k.val, hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p]
  · simp only [ofFace_q]

theorem ofLeft_ofFace {T A₁ B A₁' T' : FlowTriple Q} (d : ProdDatum T A₁ B)
    (e : FaceDatum A₁ A₁') (d' : ProdDatum T' A₁' B) (e' : FaceDatum T T')
    (h1 : e'.k.val = e.k.val) (x : CornerSlot A₁') :
    (x.ofFace e).ofLeft d = (x.ofLeft d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofFace_m, ofLeft_m] at this
      omega
    have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hle : l.val < (x.ofFace e).pos.m + 1 := by
      have := l.isLt
      simp only [ofLeft_m] at this
      exact this
    rw [ofFace_shift e' (x.ofLeft d') k ⟨k.val, hkd⟩ rfl,
      ofLeft_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
      ofLeft_emb d (x.ofFace e) l ⟨l.val, hle⟩ rfl,
      ofFace_shift e x ⟨l.val, hle⟩ ⟨k.val, hk⟩ hkl.symm, h1]
  · simp only [ofFace_p, ofLeft_p]
  · simp only [ofFace_q, ofLeft_q]

theorem ofRight_ofFace_left {T A₁ B A₁' T' : FlowTriple Q} (d : ProdDatum T A₁ B)
    (e : FaceDatum A₁ A₁') (d' : ProdDatum T' A₁' B) (e' : FaceDatum T T')
    (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val) (x : CornerSlot B) :
    x.ofRight d = (x.ofRight d').ofFace e' := by
  have hek : e.k.val < d.k.val := by
    have h := prodDatum_left_n d
    obtain ⟨k, _, hn, _⟩ := e
    change k.val < d.k.val
    omega
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofFace_m, ofRight_m] at this
      omega
    have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
    rw [ofFace_shift e' (x.ofRight d') k ⟨k.val, hkd⟩ rfl,
      ofRight_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
      ofRight_emb d x l ⟨k.val, hk⟩ hkl.symm, h1]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofRight_p]
  · simp only [ofFace_q, ofRight_q]

theorem ofLeft_ofFace_right {T A₁ B B' T' : FlowTriple Q} (d : ProdDatum T A₁ B)
    (e : FaceDatum B B') (d' : ProdDatum T' A₁ B') (e' : FaceDatum T T')
    (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val) (x : CornerSlot A₁) :
    x.ofLeft d = (x.ofLeft d').ofFace e' := by
  have he0 : 0 < e.k.val := e.h0
  have hAn : A₁.n = d.k.val := prodDatum_left_n d
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofFace_m, ofLeft_m] at this
      omega
    have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hb : (x.pos.emb ⟨k.val, hk⟩).val < A₁.n + 1 := (x.pos.emb ⟨k.val, hk⟩).isLt
    rw [ofFace_shift e' (x.ofLeft d') k ⟨k.val, hkd⟩ rfl,
      ofLeft_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
      ofLeft_emb d x l ⟨k.val, hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofLeft_p]
  · simp only [ofFace_q, ofLeft_q]

theorem ofRight_ofFace {T A₁ B B' T' : FlowTriple Q} (d : ProdDatum T A₁ B)
    (e : FaceDatum B B') (d' : ProdDatum T' A₁ B') (e' : FaceDatum T T')
    (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val) (x : CornerSlot B') :
    (x.ofFace e).ofRight d = (x.ofRight d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofFace_m, ofRight_m] at this
      omega
    have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
    have hle : l.val < (x.ofFace e).pos.m + 1 := by
      have := l.isLt
      simp only [ofRight_m] at this
      exact this
    rw [ofFace_shift e' (x.ofRight d') k ⟨k.val, hkd⟩ rfl,
      ofRight_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
      ofRight_emb d (x.ofFace e) l ⟨l.val, hle⟩ rfl,
      ofFace_shift e x ⟨l.val, hle⟩ ⟨k.val, hk⟩ hkl.symm, h1, h2]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofRight_p]
  · simp only [ofFace_q, ofRight_q]

theorem ofLeft_ofLeft {T T₁ T₂ A₁ B C : FlowTriple Q} (d₁ : ProdDatum T₁ A₁ B)
    (d₂ : ProdDatum T T₁ C) (d₄ : ProdDatum T A₁ T₂) (x : CornerSlot A₁) :
    (x.ofLeft d₁).ofLeft d₂ = x.ofLeft d₄ := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofLeft_m] at this
      omega
    have hl1 : l.val < (x.ofLeft d₁).pos.m + 1 := by
      have := l.isLt
      simp only [ofLeft_m] at this ⊢
      exact this
    rw [ofLeft_emb d₄ x k ⟨k.val, hk⟩ rfl, ofLeft_emb d₂ (x.ofLeft d₁) l ⟨l.val, hl1⟩ rfl,
      ofLeft_emb d₁ x ⟨l.val, hl1⟩ ⟨k.val, hk⟩ hkl.symm]
  · simp only [ofLeft_p]
  · simp only [ofLeft_q]

theorem ofRight_ofLeft {T T₁ T₂ A₁ B C : FlowTriple Q} (d₁ : ProdDatum T₁ A₁ B)
    (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
    (x : CornerSlot B) : (x.ofRight d₁).ofLeft d₂ = (x.ofLeft d₃).ofRight d₄ := by
  have k14 : d₁.k.val = d₄.k.val := (prodDatum_left_n d₁).symm.trans (prodDatum_left_n d₄)
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofLeft_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofLeft_m, ofRight_m] at this
      omega
    have hk' : k.val < (x.ofLeft d₃).pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hl' : l.val < (x.ofRight d₁).pos.m + 1 := by
      have := l.isLt
      simp only [ofLeft_m, ofRight_m] at this ⊢
      exact this
    rw [ofRight_emb d₄ (x.ofLeft d₃) k ⟨k.val, hk'⟩ rfl,
      ofLeft_emb d₃ x ⟨k.val, hk'⟩ ⟨k.val, hk⟩ rfl,
      ofLeft_emb d₂ (x.ofRight d₁) l ⟨l.val, hl'⟩ rfl,
      ofRight_emb d₁ x ⟨l.val, hl'⟩ ⟨k.val, hk⟩ hkl.symm, k14]
  · simp only [ofLeft_p, ofRight_p]
  · simp only [ofLeft_q, ofRight_q]

theorem ofRight_ofRight {T T₁ T₂ A₁ B C : FlowTriple Q} (d₁ : ProdDatum T₁ A₁ B)
    (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
    (x : CornerSlot C) : x.ofRight d₂ = (x.ofRight d₃).ofRight d₄ := by
  have k2 : d₂.k.val = d₄.k.val + d₃.k.val := by
    have h1 : B.n = T₁.n - d₁.k.val := prodDatum_right_n d₁
    have h2 : B.n = d₃.k.val := prodDatum_left_n d₃
    have h3 : T₁.n = d₂.k.val := prodDatum_left_n d₂
    have k14 : d₁.k.val = d₄.k.val := (prodDatum_left_n d₁).symm.trans (prodDatum_left_n d₄)
    have h4 := d₁.k.isLt
    omega
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by
      have := k.isLt
      simp only [ofRight_m] at this
      omega
    have hk' : k.val < (x.ofRight d₃).pos.m + 1 := by simpa only [ofRight_m] using hk
    rw [ofRight_emb d₄ (x.ofRight d₃) k ⟨k.val, hk'⟩ rfl,
      ofRight_emb d₃ x ⟨k.val, hk'⟩ ⟨k.val, hk⟩ rfl,
      ofRight_emb d₂ x l ⟨k.val, hk⟩ hkl.symm, k2]
    omega
  · simp only [ofRight_p]
  · simp only [ofRight_q]

end Slot

/-! ### Pullback of slots and strata -/

theorem toSlot_ofFace {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (x : CornerSlot X) : toSlot f (x.ofFace d) = (toSlot f x).ofFace (d.along f) := by
  refine SlotSame.eq ⟨(ofFace_m _ _).trans (ofFace_m d x).symm, fun k l hkl => ?_,
    (ofFace_p _ _).trans (congrArg (Generators.pullbackTotal f) (ofFace_p d x)).symm,
    (ofFace_q _ _).trans (congrArg (Generators.pullbackTotal f) (ofFace_q d x)).symm⟩
  have hk : k.val < x.pos.m + 1 := by
    have h1 := k.isLt
    have h2 : ((toSlot f x).ofFace (d.along f)).pos.m = x.pos.m := ofFace_m _ _
    omega
  exact (ofFace_shift (d.along f) (toSlot f x) k ⟨k.val, hk⟩ rfl).trans
    (ofFace_shift d x l ⟨k.val, hk⟩ hkl.symm).symm

theorem toSlot_ofLeft {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (x : CornerSlot A₁) : toSlot f (x.ofLeft d) = (toSlot f x).ofLeft (d.along f) := by
  refine SlotSame.eq ⟨(ofLeft_m _ _).trans (ofLeft_m d x).symm, fun k l hkl => ?_,
    (ofLeft_p _ _).trans (congrArg (Generators.pullbackTotal f) (ofLeft_p d x)).symm,
    (ofLeft_q _ _).trans (congrArg (Generators.pullbackTotal f) (ofLeft_q d x)).symm⟩
  have hk : k.val < x.pos.m + 1 := by
    have h1 := k.isLt
    have h2 : ((toSlot f x).ofLeft (d.along f)).pos.m = x.pos.m := ofLeft_m _ _
    omega
  exact (ofLeft_emb (d.along f) (toSlot f x) k ⟨k.val, hk⟩ rfl).trans
    (ofLeft_emb d x l ⟨k.val, hk⟩ hkl.symm).symm

theorem toSlot_ofRight {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (x : CornerSlot B₁) : toSlot f (x.ofRight d) = (toSlot f x).ofRight (d.along f) := by
  refine SlotSame.eq ⟨(ofRight_m _ _).trans (ofRight_m d x).symm, fun k l hkl => ?_,
    (ofRight_p _ _).trans (congrArg (Generators.pullbackTotal f) (ofRight_p d x)).symm,
    (ofRight_q _ _).trans (congrArg (Generators.pullbackTotal f) (ofRight_q d x)).symm⟩
  have hk : k.val < x.pos.m + 1 := by
    have h1 := k.isLt
    have h2 : ((toSlot f x).ofRight (d.along f)).pos.m = x.pos.m := ofRight_m _ _
    omega
  exact (ofRight_emb (d.along f) (toSlot f x) k ⟨k.val, hk⟩ rfl).trans
    (ofRight_emb d x l ⟨k.val, hk⟩ hkl.symm).symm

theorem kappa_faceStratum {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (E.X.pullback f).Strata X) :
    kappa E f T (faceStratum (E.X.pullback f) d s) =
      faceStratum E.X (d.along f) (kappa E f X s) := by
  obtain ⟨a1, a2, a3⟩ := faceStratum_data (E.X.pullback f) d s
  obtain ⟨b1, b2, b3⟩ := faceStratum_data E.X (d.along f) (kappa E f X s)
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (a1.trans b1.symm) (a2.trans b2.symm) fun i i' hi => ?_
  have hj : i.val < s.1.m := lt_of_lt_of_eq i.isLt a1
  refine (slot_alongF f _ i).trans ?_
  rw [b3 i' ⟨i.val, hj⟩ hi.symm, a3 i ⟨i.val, hj⟩ rfl, toSlot_ofFace]
  exact congrArg (fun x => CornerSlot.ofFace (d.along f) x) (slot_alongF f s.1 ⟨i.val, hj⟩).symm

theorem kappa_prodStratum {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (a : (E.X.pullback f).Strata A₁) (b : (E.X.pullback f).Strata B₁) :
    kappa E f T (prodStratum (E.X.pullback f) d a b) =
      prodStratum E.X (d.along f) (kappa E f A₁ a) (kappa E f B₁ b) := by
  obtain ⟨a1, a2, a3, a4⟩ := prodStratum_data (E.X.pullback f) d a b
  obtain ⟨b1, b2, b3, b4⟩ := prodStratum_data E.X (d.along f) (kappa E f A₁ a) (kappa E f B₁ b)
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (a1.trans b1.symm) (a2.trans b2.symm) fun i i' hi => ?_
  refine (slot_alongF f _ i).trans ?_
  by_cases c : i.val < a.1.m
  · rw [b3 i' ⟨i.val, c⟩ hi.symm, a3 i ⟨i.val, c⟩ rfl, toSlot_ofLeft]
    exact congrArg (fun x => CornerSlot.ofLeft (d.along f) x)
      (slot_alongF f a.1 ⟨i.val, c⟩).symm
  · have h1 : i.val < a.1.m + b.1.m := lt_of_lt_of_eq i.isLt a1
    have hj : i.val - a.1.m < b.1.m := by omega
    have hi1 : i.val = a.1.m + (i.val - a.1.m) := by omega
    have hi2 : i'.val = a.1.m + (i.val - a.1.m) := by omega
    rw [b4 i' ⟨i.val - a.1.m, hj⟩ hi2, a4 i ⟨i.val - a.1.m, hj⟩ hi1, toSlot_ofRight]
    exact congrArg (fun x => CornerSlot.ofRight (d.along f) x)
      (slot_alongF f b.1 ⟨_, hj⟩).symm

/-! ### The identifications of `A` with a named target stratum -/

def faceIdxAt {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X) (s₂ : E.X.Strata T)
    (h : faceStratum E.X d s = s₂) (a : cornerIndex E.toFlowCategoryDiagram A.index X s) :
    cornerIndex E.toFlowCategoryDiagram A.index T s₂ :=
  h ▸ faceIdx (D := E.toFlowCategoryDiagram) A.index d s a

theorem faceIdxAt_val {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X)
    (s₂ : E.X.Strata T) (h : faceStratum E.X d s = s₂)
    (a : cornerIndex E.toFlowCategoryDiagram A.index X s) :
    (faceIdxAt A d s s₂ h a).1.1 = a.1.1.ofFace d := by
  subst h
  rfl

theorem faceIdxAt_heq {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X)
    (s₂ : E.X.Strata T) (h : faceStratum E.X d s = s₂)
    (a : cornerIndex E.toFlowCategoryDiagram A.index X s) :
    HEq (faceIdxAt A d s s₂ h a).2 a.2 := by
  subst h
  exact cast_heq _ _

def faceSpaceAt {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X) (s₂ : E.X.Strata T)
    (h : faceStratum E.X d s = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index X s)) :
    (A.atlas X s).atlas.charts.space I ≃ₜ
      (A.atlas T s₂).atlas.charts.space (I.image (faceIdxAt A d s s₂ h)) := by
  subst h
  exact A.identification.face d s I

theorem faceSpaceAt_isRestriction {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X)
    (s₂ : E.X.Strata T) (h : faceStratum E.X d s = s₂) :
    IsRestriction (A.atlas X s).atlas.toPre (A.atlas T s₂).atlas.toPre (faceIdxAt A d s s₂ h)
      (fun x y => y.1 = E.X.toFModuleData.faceMap d x.1) (faceSpaceAt A d s s₂ h) := by
  subst h
  exact A.identification.face_isRestriction d s

theorem faceSpaceAt_level {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X)
    (s₂ : E.X.Strata T) (h : faceStratum E.X d s = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index X s))
    (y : (A.atlas X s).atlas.charts.space I) :
    ((A.atlas T s₂).chartLevel _ (faceSpaceAt A d s s₂ h I y)).1 =
      faceStratum E.X d ((A.atlas X s).chartLevel I y).1 := by
  subst h
  exact A.identification.face_level d s I y

theorem faceSpaceAt_heq {T X : FlowTriple P} (d : FaceDatum T X) (s : E.X.Strata X)
    (s₂ : E.X.Strata T) (h : faceStratum E.X d s = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index X s))
    (y : (A.atlas X s).atlas.charts.space I) :
    HEq (faceSpaceAt A d s s₂ h I y) (A.identification.face d s I y) := by
  subst h
  rfl

def prodIdxAt {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (a : cornerIndex E.toFlowCategoryDiagram A.index A₁ sA ⊕
      cornerIndex E.toFlowCategoryDiagram A.index B₁ sB) :
    cornerIndex E.toFlowCategoryDiagram A.index T s₂ :=
  h ▸ prodIdx (D := E.toFlowCategoryDiagram) A.index d sA sB a

theorem prodIdxAt_inl_val {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (a : cornerIndex E.toFlowCategoryDiagram A.index A₁ sA) :
    (prodIdxAt A d sA sB s₂ h (Sum.inl a)).1.1 = a.1.1.ofLeft d := by
  subst h
  rfl

theorem prodIdxAt_inr_val {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (b : cornerIndex E.toFlowCategoryDiagram A.index B₁ sB) :
    (prodIdxAt A d sA sB s₂ h (Sum.inr b)).1.1 = b.1.1.ofRight d := by
  subst h
  rfl

theorem prodIdxAt_inl_heq {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (a : cornerIndex E.toFlowCategoryDiagram A.index A₁ sA) :
    HEq (prodIdxAt A d sA sB s₂ h (Sum.inl a)).2 a.2 := by
  subst h
  exact cast_heq _ _

theorem prodIdxAt_inr_heq {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (b : cornerIndex E.toFlowCategoryDiagram A.index B₁ sB) :
    HEq (prodIdxAt A d sA sB s₂ h (Sum.inr b)).2 b.2 := by
  subst h
  exact cast_heq _ _

def prodSpaceAt {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA))
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB)) :
    (A.atlas A₁ sA).atlas.charts.space I × (A.atlas B₁ sB).atlas.charts.space J ≃ₜ
      (A.atlas T s₂).atlas.charts.space ((I.disjSum J).image (prodIdxAt A d sA sB s₂ h)) := by
  subst h
  exact A.identification.prod d sA sB I J

theorem prodSpaceAt_isRestrictionOfProd {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁)
    (sA : E.X.Strata A₁) (sB : E.X.Strata B₁) (s₂ : E.X.Strata T)
    (h : prodStratum E.X d sA sB = s₂) :
    IsRestrictionOfProd (A.atlas A₁ sA).atlas.toPre (A.atlas B₁ sB).atlas.toPre
      (A.atlas T s₂).atlas.toPre (prodIdxAt A d sA sB s₂ h)
      (fun x y => y.1 = E.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (E.X.obj A₁) (E.X.obj B₁)).symm (x.1.1, x.2.1)))
      (prodSpaceAt A d sA sB s₂ h) := by
  subst h
  exact A.identification.prod_isRestrictionOfProd d sA sB

theorem prodSpaceAt_level {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA))
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB))
    (y : (A.atlas A₁ sA).atlas.charts.space I × (A.atlas B₁ sB).atlas.charts.space J) :
    ((A.atlas T s₂).chartLevel _ (prodSpaceAt A d sA sB s₂ h I J y)).1 =
      prodStratum E.X d ((A.atlas A₁ sA).chartLevel I y.1).1
        ((A.atlas B₁ sB).chartLevel J y.2).1 := by
  subst h
  exact A.identification.prod_level d sA sB I J y

theorem prodSpaceAt_heq {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) (sA : E.X.Strata A₁)
    (sB : E.X.Strata B₁) (s₂ : E.X.Strata T) (h : prodStratum E.X d sA sB = s₂)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA))
    (J : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB))
    (y : (A.atlas A₁ sA).atlas.charts.space I × (A.atlas B₁ sB).atlas.charts.space J) :
    HEq (prodSpaceAt A d sA sB s₂ h I J y) (A.identification.prod d sA sB I J y) := by
  subst h
  rfl

/-! ### Congruences for the identifications of `A` -/

theorem restr_congr (t : FlowTriple P) {s s₂ s' s₂' : E.X.Strata t} (hs : s = s₂)
    (hs' : s' = s₂') (h : s ≤ s') (h₂ : s₂ ≤ s₂')
    {J : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s')}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s₂')} (hJ : HEq J J₂)
    {u : (A.atlas t s').atlas.charts.space J} {v : (A.atlas t s₂').atlas.charts.space J₂}
    (huv : HEq u v) (hu : (A.atlas t s').chartLevel J u ≤ ⟨s, h⟩)
    (hv : (A.atlas t s₂').chartLevel J₂ v ≤ ⟨s₂, h₂⟩) :
    HEq (A.identification.restr t s s' h J ⟨u, hu⟩)
      (A.identification.restr t s₂ s₂' h₂ J₂ ⟨v, hv⟩) := by
  subst hs hs'
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq huv
  rfl

theorem face_congr {T X : FlowTriple P} (d : FaceDatum T X) {s s₂ : E.X.Strata X} (hs : s = s₂)
    {J : Finset (cornerIndex E.toFlowCategoryDiagram A.index X s)}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index X s₂)} (hJ : HEq J J₂)
    {u : (A.atlas X s).atlas.charts.space J} {v : (A.atlas X s₂).atlas.charts.space J₂}
    (huv : HEq u v) :
    HEq (A.identification.face d s J u) (A.identification.face d s₂ J₂ v) := by
  subst hs
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq huv
  rfl

theorem prod_congr {T A₁ B₁ : FlowTriple P} (d : ProdDatum T A₁ B₁) {sA sA₂ : E.X.Strata A₁}
    (hA : sA = sA₂) {sB sB₂ : E.X.Strata B₁} (hB : sB = sB₂)
    {I : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA)}
    {I₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index A₁ sA₂)} (hI : HEq I I₂)
    {J : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB)}
    {J₂ : Finset (cornerIndex E.toFlowCategoryDiagram A.index B₁ sB₂)} (hJ : HEq J J₂)
    {u : (A.atlas A₁ sA).atlas.charts.space I} {u₂ : (A.atlas A₁ sA₂).atlas.charts.space I₂}
    (hu : HEq u u₂)
    {v : (A.atlas B₁ sB).atlas.charts.space J} {v₂ : (A.atlas B₁ sB₂).atlas.charts.space J₂}
    (hv : HEq v v₂) :
    HEq (A.identification.prod d sA sB I J (u, v))
      (A.identification.prod d sA₂ sB₂ I₂ J₂ (u₂, v₂)) := by
  subst hA hB
  obtain rfl := eq_of_heq hI
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  rfl

/-! ### (i) for `f*A` -/

theorem restr_level_iff (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t)
    (h : s ≤ s') (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s'))
    (y : (chartAtlas A f t s').atlas.charts.space I) :
    (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩ ↔
      (A.atlas (t.along f) (kappa E f t s')).chartLevel _ (chartSpace A f t s' I y) ≤
        ⟨kappa E f t s, (kappa E f t).monotone h⟩ := by
  rw [chartSpace_level A f t s' I y]
  exact ((strataEquiv E f t s').le_iff_le (x := (chartAtlas A f t s').chartLevel I y)
    (y := ⟨s, h⟩)).symm

theorem restr_image_eq (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t)
    (h : s ≤ s') (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s')) :
    (I.image (idxEquiv A f t s')).image
        (restrIdx (D := E.toFlowCategoryDiagram) A.index ((kappa E f t).monotone h)) =
      (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) h)).image (idxEquiv A f t s) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => cornerIndex_ext _ _ rfl HEq.rfl

def restrChart (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t) (h : s ≤ s')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s')) :
    {y : (chartAtlas A f t s').atlas.charts.space I //
        (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩} ≃ₜ
      (chartAtlas A f t s).atlas.charts.space (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) h)) :=
  (subtypeHomeo (chartSpace A f t s' I)
      (q := fun z => (A.atlas (t.along f) (kappa E f t s')).chartLevel _ z ≤
        ⟨kappa E f t s, (kappa E f t).monotone h⟩)
      (restr_level_iff A f t s s' h I)).trans
    ((A.identification.restr (t.along f) (kappa E f t s) (kappa E f t s')
        ((kappa E f t).monotone h) (I.image (idxEquiv A f t s'))).trans
      ((spaceCongr (A.atlas (t.along f) (kappa E f t s)).atlas.charts
          (restr_image_eq A f t s s' h I)).trans
        (chartSpace A f t s (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) h))).symm))

theorem restrChart_heq (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t)
    (h : s ≤ s') (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s'))
    (y : {y : (chartAtlas A f t s').atlas.charts.space I //
      (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩}) :
    HEq (chartSpace A f t s _ (restrChart A f t s s' h I y))
      (A.identification.restr (t.along f) (kappa E f t s) (kappa E f t s')
        ((kappa E f t).monotone h) (I.image (idxEquiv A f t s'))
        ⟨chartSpace A f t s' I y.1, (restr_level_iff A f t s s' h I y.1).1 y.2⟩) := by
  unfold restrChart
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact spaceCongr_heq _ _ _

theorem restrChart_isRestriction (t : FlowTriple (Generators.pullback f P))
    (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t) (h : s ≤ s') :
    IsRestriction ((chartAtlas A f t s').closedStratumPre ⟨s, h⟩) (chartAtlas A f t s).atlas.toPre
      (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) h) (fun x y => y.1 = x.1.1) (restrChart A f t s s' h) := by
  have h4 := (chartSpace_facts A f t s').2.2.2.1
  have hle : ∀ I y, (A.atlas (t.along f) (kappa E f t s')).chartLevel _
      (chartSpace A f t s' I y) ≤ ⟨kappa E f t s, (kappa E f t).monotone h⟩ ↔
        (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩ :=
    fun I y => (restr_level_iff A f t s s' h I y).symm
  have hlt : ∀ I y, (A.atlas (t.along f) (kappa E f t s')).chartLevel _
      (chartSpace A f t s' I y) < ⟨kappa E f t s, (kappa E f t).monotone h⟩ ↔
        (chartAtlas A f t s').chartLevel I y < ⟨s, h⟩ := fun I y => by
    rw [chartSpace_level A f t s' I y]
    exact (strataEquiv E f t s').lt_iff_lt (x := (chartAtlas A f t s').chartLevel I y)
      (y := ⟨s, h⟩)
  let gA : ↥(VA.closedStratum (chartAtlas A f t s').baseStrata ⟨s, h⟩) ≃
      ↥(VA.closedStratum (A.atlas (t.along f) (kappa E f t s')).baseStrata
        ⟨kappa E f t s, (kappa E f t).monotone h⟩) :=
    (cornerHomeo E f t s').toEquiv.subtypeEquiv fun x => by
      show (chartAtlas A f t s').baseStrata.level x ≤ ⟨s, h⟩ ↔
        (A.atlas (t.along f) (kappa E f t s')).baseStrata.level (cornerHomeo E f t s' x) ≤
          ⟨kappa E f t s, (kappa E f t).monotone h⟩
      rw [h4 x]
      exact (strataEquiv E f t s').symm_apply_le
  have RA := isRestriction_closedStratum (chartAtlas A f t s')
    (A.atlas (t.along f) (kappa E f t s')) (cornerHomeo E f t s') (chartSpace A f t s')
    (chartSpace_isRestriction A f t s') ⟨s, h⟩ ⟨kappa E f t s, (kappa E f t).monotone h⟩
    hle hlt gA (fun _ => rfl)
  exact isRestriction_sandwich gA (cornerHomeo E f t s).toEquiv RA
    (chartSpace_isRestriction A f t s)
    (A.identification.restr_isRestriction (t.along f) (kappa E f t s) (kappa E f t s')
      ((kappa E f t).monotone h))
    (fun i => cornerIndex_ext _ _ rfl HEq.rfl)
    (fun I y => restrChart_heq A f t s s' h I y) (fun x y => Iff.rfl)

theorem restrChart_level (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata t)
    (h : s ≤ s') (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s'))
    (y : {y : (chartAtlas A f t s').atlas.charts.space I //
      (chartAtlas A f t s').chartLevel I y ≤ ⟨s, h⟩}) :
    ((chartAtlas A f t s).chartLevel _ (restrChart A f t s s' h I y)).1 =
      ((chartAtlas A f t s').chartLevel I y.1).1 := by
  apply (kappa E f t).injective
  refine (chartSpace_level_val A f t s _ _).symm.trans ?_
  refine (congrArg Subtype.val (_root_.ImplicitAtlas.Full.FA.ResolutionPullback.level_congr
    (A.atlas (t.along f) (kappa E f t s)).atlas.charts
    (fun J z => (A.atlas (t.along f) (kappa E f t s)).chartLevel J z)
    (restr_image_eq A f t s s' h I).symm (restrChart_heq A f t s s' h I y))).trans ?_
  exact (A.identification.restr_level _ _ _ _ _ _).trans (chartSpace_level_val A f t s' I y.1)

/-! ### (ii) for `f*A` -/

theorem idx_face {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s) :
    idxEquiv A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s) (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s a) =
      faceIdxAt A (d.along f) (kappa E f X s) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))
        (kappa_faceStratum (E := E) f d s).symm (idxEquiv A f X s a) := by
  refine cornerIndex_ext _ _ ?_ ?_
  · rw [faceIdxAt_val]
    exact toSlot_ofFace f d a.1.1
  · refine (idxEquiv_heq _ _ _ _ _).trans (HEq.trans ?_ (faceIdxAt_heq _ _ _ _ _ _).symm)
    exact (cast_heq _ _).trans (idxEquiv_heq _ _ _ _ _).symm

theorem face_image_eq {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s)) :
    (I.image (idxEquiv A f X s)).image
        (faceIdxAt A (d.along f) (kappa E f X s) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))
          (kappa_faceStratum (E := E) f d s).symm) =
      (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s)).image
        (idxEquiv A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => (idx_face A f d s a).symm

def faceChart {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s)) :
    (chartAtlas A f X s).atlas.charts.space I ≃ₜ
      (chartAtlas A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)).atlas.charts.space
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s)) :=
  (chartSpace A f X s I).trans
    ((faceSpaceAt A (d.along f) (kappa E f X s) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))
        (kappa_faceStratum (E := E) f d s).symm (I.image (idxEquiv A f X s))).trans
      ((spaceCongr (A.atlas (T.along f) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))).atlas.charts
          (face_image_eq A f d s I)).trans
        (chartSpace A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)
          (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s))).symm))

theorem faceChart_heq {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s))
    (y : (chartAtlas A f X s).atlas.charts.space I) :
    HEq (chartSpace A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s) _ (faceChart A f d s I y))
      (faceSpaceAt A (d.along f) (kappa E f X s) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))
        (kappa_faceStratum (E := E) f d s).symm (I.image (idxEquiv A f X s))
        (chartSpace A f X s I y)) := by
  unfold faceChart
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact spaceCongr_heq _ _ _

theorem faceChart_heq' {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s))
    (y : (chartAtlas A f X s).atlas.charts.space I) :
    HEq (chartSpace A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s) _ (faceChart A f d s I y))
      (A.identification.face (d.along f) (kappa E f X s) (I.image (idxEquiv A f X s))
        (chartSpace A f X s I y)) :=
  (faceChart_heq A f d s I y).trans (faceSpaceAt_heq _ _ _ _ _ _ _)

theorem faceChart_isRestriction {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) :
    IsRestriction (chartAtlas A f X s).atlas.toPre
      (chartAtlas A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)).atlas.toPre (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s)
      (fun x y => y.1 = (diagram E f).toFlowCategoryDiagram.X.toFModuleData.faceMap d x.1) (faceChart A f d s) := by
  refine isRestriction_sandwich (cornerHomeo E f X s).toEquiv
    (cornerHomeo E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)).toEquiv (chartSpace_isRestriction A f X s)
    (chartSpace_isRestriction A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))
    (faceSpaceAt_isRestriction A (d.along f) (kappa E f X s) _
      (kappa_faceStratum (E := E) f d s).symm)
    (fun i => idx_face A f d s i) (fun I y => faceChart_heq A f d s I y) (fun x y => ?_)
  have h := FModuleData.pullback_faceMap f E.X.toFModuleData d
  exact Iff.of_eq (congrArg (fun m => y.1 = m x.1) h)

theorem faceChart_level {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata X) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s))
    (y : (chartAtlas A f X s).atlas.charts.space I) :
    ((chartAtlas A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s)).chartLevel _ (faceChart A f d s I y)).1 =
      faceStratum (diagram E f).toFlowCategoryDiagram.X d ((chartAtlas A f X s).chartLevel I y).1 := by
  apply (kappa E f T).injective
  refine Eq.trans ?_ (kappa_faceStratum (E := E) f d _).symm
  refine (chartSpace_level_val A f T _ _ _).symm.trans ?_
  refine (congrArg Subtype.val (_root_.ImplicitAtlas.Full.FA.ResolutionPullback.level_congr
    (A.atlas (T.along f) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))).atlas.charts
    (fun J z => (A.atlas (T.along f) (kappa E f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s))).chartLevel J z)
    (face_image_eq A f d s I).symm (faceChart_heq A f d s I y))).trans ?_
  refine (faceSpaceAt_level A (d.along f) _ _ _ _ _).trans ?_
  exact congrArg (faceStratum E.X (d.along f)) (chartSpace_level_val A f X s I y)

/-! ### (iii) for `f*A` -/

theorem idx_prod {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (c : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA ⊕ cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB) :
    idxEquiv A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB) (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB c) =
      prodIdxAt A (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB)
        (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)) (kappa_prodStratum (E := E) f d sA sB).symm
        (Sum.map (idxEquiv A f A₁ sA) (idxEquiv A f B₁ sB) c) := by
  rcases c with a | b
  · refine cornerIndex_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (prodIdxAt_inl_val _ _ _ _ _ _ _).symm
      exact toSlot_ofLeft f d a.1.1
    · refine (idxEquiv_heq _ _ _ _ _).trans (HEq.trans ?_ (prodIdxAt_inl_heq _ _ _ _ _ _ _).symm)
      exact (cast_heq _ _).trans (idxEquiv_heq _ _ _ _ _).symm
  · refine cornerIndex_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (prodIdxAt_inr_val _ _ _ _ _ _ _).symm
      exact toSlot_ofRight f d b.1.1
    · refine (idxEquiv_heq _ _ _ _ _).trans (HEq.trans ?_ (prodIdxAt_inr_heq _ _ _ _ _ _ _).symm)
      exact (cast_heq _ _).trans (idxEquiv_heq _ _ _ _ _).symm

theorem prod_image_eq {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB)) :
    ((I.image (idxEquiv A f A₁ sA)).disjSum (J.image (idxEquiv A f B₁ sB))).image
        (prodIdxAt A (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB)
          (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)) (kappa_prodStratum (E := E) f d sA sB).symm) =
      ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB)).image
        (idxEquiv A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)) := by
  rw [disjSum_image_map, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun c _ => (idx_prod A f d sA sB c).symm

def prodChart {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB)) :
    (chartAtlas A f A₁ sA).atlas.charts.space I × (chartAtlas A f B₁ sB).atlas.charts.space J ≃ₜ
      (chartAtlas A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)).atlas.charts.space
        ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB)) :=
  ((chartSpace A f A₁ sA I).prodCongr (chartSpace A f B₁ sB J)).trans
    ((prodSpaceAt A (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB)
        (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)) (kappa_prodStratum (E := E) f d sA sB).symm
        (I.image (idxEquiv A f A₁ sA)) (J.image (idxEquiv A f B₁ sB))).trans
      ((spaceCongr (A.atlas (T.along f) (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB))).atlas.charts
          (prod_image_eq A f d sA sB I J)).trans
        (chartSpace A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)
          ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB))).symm))

theorem prodChart_heq {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (y : (chartAtlas A f A₁ sA).atlas.charts.space I ×
      (chartAtlas A f B₁ sB).atlas.charts.space J) :
    HEq (chartSpace A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB) _ (prodChart A f d sA sB I J y))
      (prodSpaceAt A (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB)
        (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)) (kappa_prodStratum (E := E) f d sA sB).symm
        (I.image (idxEquiv A f A₁ sA)) (J.image (idxEquiv A f B₁ sB))
        (chartSpace A f A₁ sA I y.1, chartSpace A f B₁ sB J y.2)) := by
  unfold prodChart
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact spaceCongr_heq _ _ _

theorem prodChart_heq' {T A₁ B₁ : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A₁ B₁)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (y : (chartAtlas A f A₁ sA).atlas.charts.space I ×
      (chartAtlas A f B₁ sB).atlas.charts.space J) :
    HEq (chartSpace A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB) _ (prodChart A f d sA sB I J y))
      (A.identification.prod (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB)
        (I.image (idxEquiv A f A₁ sA)) (J.image (idxEquiv A f B₁ sB))
        (chartSpace A f A₁ sA I y.1, chartSpace A f B₁ sB J y.2)) :=
  (prodChart_heq A f d sA sB I J y).trans (prodSpaceAt_heq _ _ _ _ _ _ _ _ _)

theorem prodChart_isRestrictionOfProd {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁) :
    IsRestrictionOfProd (chartAtlas A f A₁ sA).atlas.toPre (chartAtlas A f B₁ sB).atlas.toPre
      (chartAtlas A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)).atlas.toPre
      (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB)
      (fun x y => y.1 = (diagram E f).toFlowCategoryDiagram.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo ((diagram E f).toFlowCategoryDiagram.X.obj A₁) ((diagram E f).toFlowCategoryDiagram.X.obj B₁)).symm (x.1.1, x.2.1)))
      (prodChart A f d sA sB) := by
  refine isRestrictionOfProd_sandwich (cornerHomeo E f A₁ sA).toEquiv
    (cornerHomeo E f B₁ sB).toEquiv (cornerHomeo E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)).toEquiv
    (chartSpace_isRestriction A f A₁ sA) (chartSpace_isRestriction A f B₁ sB)
    (chartSpace_isRestriction A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB))
    (prodSpaceAt_isRestrictionOfProd A (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB) _
      (kappa_prodStratum (E := E) f d sA sB).symm)
    (fun i => idx_prod A f d sA sB i) (fun I J y => prodChart_heq A f d sA sB I J y)
    (fun x y => ?_)
  have h := FModuleData.pullback_prodMap f E.X.toFModuleData d
  exact Iff.of_eq (congrArg (fun m => y.1 = m ((TopCat.tensorHomeo
    (E.X.obj (A₁.along f)) (E.X.obj (B₁.along f))).symm (x.1.1, x.2.1))) h)

theorem prodChart_level {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (y : (chartAtlas A f A₁ sA).atlas.charts.space I ×
      (chartAtlas A f B₁ sB).atlas.charts.space J) :
    ((chartAtlas A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB)).chartLevel _
        (prodChart A f d sA sB I J y)).1 =
      prodStratum (diagram E f).toFlowCategoryDiagram.X d ((chartAtlas A f A₁ sA).chartLevel I y.1).1
        ((chartAtlas A f B₁ sB).chartLevel J y.2).1 := by
  apply (kappa E f T).injective
  refine Eq.trans ?_ (kappa_prodStratum (E := E) f d _ _).symm
  refine (chartSpace_level_val A f T _ _ _).symm.trans ?_
  refine (congrArg Subtype.val (_root_.ImplicitAtlas.Full.FA.ResolutionPullback.level_congr
    (A.atlas (T.along f) (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB))).atlas.charts
    (fun J z => (A.atlas (T.along f) (kappa E f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB))).chartLevel J z)
    (prod_image_eq A f d sA sB I J).symm (prodChart_heq A f d sA sB I J y))).trans ?_
  refine (prodSpaceAt_level A (d.along f) _ _ _ _ _ _ _).trans ?_
  exact congrArg₂ (prodStratum E.X (d.along f)) (chartSpace_level_val A f A₁ sA I y.1)
    (chartSpace_level_val A f B₁ sB J y.2)

/-! ### Compatibilities -/

theorem idx_faceIdx_heq {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X)
    (s : (diagram E f).X.Strata X)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s) :
    HEq (idxEquiv A f T (faceStratum (diagram E f).X d s)
      (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d s a)).2 a.2 :=
  (idxEquiv_heq _ _ _ _ _).trans (cast_heq _ _)

theorem idx_prodIdx_inl_heq {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (sA : (diagram E f).X.Strata A₁) (sB : (diagram E f).X.Strata B₁)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA) :
    HEq (idxEquiv A f T (prodStratum (diagram E f).X d sA sB)
      (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB (Sum.inl a))).2
        a.2 :=
  (idxEquiv_heq _ _ _ _ _).trans (cast_heq _ _)

theorem idx_prodIdx_inr_heq {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (sA : (diagram E f).X.Strata A₁) (sB : (diagram E f).X.Strata B₁)
    (b : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB) :
    HEq (idxEquiv A f T (prodStratum (diagram E f).X d sA sB)
      (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d sA sB (Sum.inr b))).2
        b.2 :=
  (idxEquiv_heq _ _ _ _ _).trans (cast_heq _ _)

theorem heq_of_chartSpace (t : FlowTriple (Generators.pullback f P)) {s₁ s₂ : (diagram E f).toFlowCategoryDiagram.X.Strata t}
    (hs : s₁ = s₂) {I₁ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s₁)}
    {I₂ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s₂)} (hI : HEq I₁ I₂)
    {u : (chartAtlas A f t s₁).atlas.charts.space I₁}
    {v : (chartAtlas A f t s₂).atlas.charts.space I₂}
    (h : HEq (chartSpace A f t s₁ I₁ u) (chartSpace A f t s₂ I₂ v)) : HEq u v := by
  subst hs
  obtain rfl := eq_of_heq hI
  exact heq_of_eq ((chartSpace A f t s₁ I₁).injective (eq_of_heq h))

theorem identification_restr_trans (t : FlowTriple (Generators.pullback f P))
    (s s' s'' : (diagram E f).toFlowCategoryDiagram.X.Strata t) (h : s ≤ s') (h' : s' ≤ s'')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s''))
    (y : (chartAtlas A f t s'').atlas.charts.space I)
    (hy : (chartAtlas A f t s'').chartLevel I y ≤ ⟨s, le_trans h h'⟩)
    (hy' : (chartAtlas A f t s'').chartLevel I y ≤ ⟨s', h'⟩)
    (hz : (chartAtlas A f t s').chartLevel _ (restrChart A f t s' s'' h' I ⟨y, hy'⟩) ≤ ⟨s, h⟩) :
    HEq (restrChart A f t s s'' (le_trans h h') I ⟨y, hy⟩)
      (restrChart A f t s s' h _ ⟨restrChart A f t s' s'' h' I ⟨y, hy'⟩, hz⟩) := by
  have hz' := le_of_eq_of_le
    (_root_.ImplicitAtlas.Full.FA.ResolutionPullback.level_congr
      (A.atlas (t.along f) (kappa E f t s')).atlas.charts
      (fun J z => (A.atlas (t.along f) (kappa E f t s')).chartLevel J z)
      (restr_image_eq A f t s' s'' h' I).symm (restrChart_heq A f t s' s'' h' I ⟨y, hy'⟩)).symm
    ((restr_level_iff A f t s s' h _ _).1 hz)
  refine heq_of_chartSpace A f t rfl (heq_of_eq ?_) ?_
  · rw [Finset.image_image]
    exact Finset.image_congr fun a _ => cornerIndex_ext _ _ rfl HEq.rfl
  refine (restrChart_heq A f t s s'' (le_trans h h') I ⟨y, hy⟩).trans (HEq.trans
    (A.identification.restr_trans (t.along f) (kappa E f t s) (kappa E f t s')
      (kappa E f t s'') ((kappa E f t).monotone h) ((kappa E f t).monotone h') _
      (chartSpace A f t s'' I y) ((restr_level_iff A f t s s'' (le_trans h h') I y).1 hy)
      ((restr_level_iff A f t s' s'' h' I y).1 hy') hz')
    (HEq.trans ?_ (restrChart_heq A f t s s' h _ _).symm))
  exact restr_congr A _ rfl rfl _ _ (heq_of_eq (restr_image_eq A f t s' s'' h' I))
    (restrChart_heq A f t s' s'' h' I ⟨y, hy'⟩).symm _ _

theorem identification_face_restr {T X : FlowTriple (Generators.pullback f P)}
    (d : FaceDatum T X) (s s' : (diagram E f).toFlowCategoryDiagram.X.Strata X) (h : s ≤ s')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) X s'))
    (y : (chartAtlas A f X s').atlas.charts.space I)
    (hy : (chartAtlas A f X s').chartLevel I y ≤ ⟨s, h⟩)
    (hz : (chartAtlas A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s')).chartLevel _ (faceChart A f d s' I y) ≤
      ⟨faceStratum (diagram E f).toFlowCategoryDiagram.X d s, faceStratum_mono (diagram E f).toFlowCategoryDiagram.X d h⟩) :
    HEq (faceChart A f d s _ (restrChart A f X s s' h I ⟨y, hy⟩))
      (restrChart A f T (faceStratum (diagram E f).toFlowCategoryDiagram.X d s) (faceStratum (diagram E f).toFlowCategoryDiagram.X d s')
        (faceStratum_mono (diagram E f).toFlowCategoryDiagram.X d h) _ ⟨faceChart A f d s' I y, hz⟩) := by
  have hy' := (restr_level_iff A f X s s' h I y).1 hy
  have hz' : (A.atlas (T.along f) (faceStratum E.X (d.along f) (kappa E f X s'))).chartLevel _
      (A.identification.face (d.along f) (kappa E f X s') (I.image (idxEquiv A f X s'))
        (chartSpace A f X s' I y)) ≤
      ⟨faceStratum E.X (d.along f) (kappa E f X s),
        faceStratum_mono E.X (d.along f) ((kappa E f X).monotone h)⟩ :=
    le_of_eq_of_le (α := E.X.Strata (T.along f))
      (A.identification.face_level (d.along f) (kappa E f X s') _ (chartSpace A f X s' I y))
      (faceStratum_mono E.X (d.along f) hy')
  refine heq_of_chartSpace A f T rfl (heq_of_eq ?_) ?_
  · rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => cornerIndex_ext _ _ rfl HEq.rfl
  refine (faceChart_heq' A f d s _ _).trans (HEq.trans
    (face_congr A (d.along f) rfl (heq_of_eq (restr_image_eq A f X s s' h I).symm)
      (restrChart_heq A f X s s' h I ⟨y, hy⟩)) (HEq.trans
    (A.identification.face_restr (d.along f) (kappa E f X s) (kappa E f X s')
      ((kappa E f X).monotone h) _ (chartSpace A f X s' I y) hy' hz')
    (HEq.trans ?_ (restrChart_heq A f T _ _ _ _ _).symm)))
  refine restr_congr A _ (kappa_faceStratum (E := E) f d s).symm
    (kappa_faceStratum (E := E) f d s').symm _ _ ?_ (faceChart_heq' A f d s' I y).symm _ _
  rw [Finset.image_image, Finset.image_image]
  exact image_heq (kappa_faceStratum (E := E) f d s').symm I _ _
    (fun a => (toSlot_ofFace f d a.1.1).symm)
    (fun a => (cast_heq _ _).trans ((idxEquiv_heq _ _ _ _ _).trans
          (idx_faceIdx_heq A f d s' a).symm))

theorem identification_prod_restr {T A₁ B₁ : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (sA sA' : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB sB' : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (hA : sA ≤ sA') (hB : sB ≤ sB') (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA'))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB'))
    (y : (chartAtlas A f A₁ sA').atlas.charts.space I ×
      (chartAtlas A f B₁ sB').atlas.charts.space J)
    (h₁ : (chartAtlas A f A₁ sA').chartLevel I y.1 ≤ ⟨sA, hA⟩)
    (h₂ : (chartAtlas A f B₁ sB').chartLevel J y.2 ≤ ⟨sB, hB⟩)
    (hz : (chartAtlas A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA' sB')).chartLevel _
      (prodChart A f d sA' sB' I J y) ≤
        ⟨prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB, prodStratum_mono (diagram E f).toFlowCategoryDiagram.X d hA hB⟩) :
    HEq (prodChart A f d sA sB _ _
        (restrChart A f A₁ sA sA' hA I ⟨y.1, h₁⟩, restrChart A f B₁ sB sB' hB J ⟨y.2, h₂⟩))
      (restrChart A f T (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA sB) (prodStratum (diagram E f).toFlowCategoryDiagram.X d sA' sB')
        (prodStratum_mono (diagram E f).toFlowCategoryDiagram.X d hA hB) _ ⟨prodChart A f d sA' sB' I J y, hz⟩) := by
  have h₁' := (restr_level_iff A f A₁ sA sA' hA I y.1).1 h₁
  have h₂' := (restr_level_iff A f B₁ sB sB' hB J y.2).1 h₂
  have hz' : (A.atlas (T.along f) (prodStratum E.X (d.along f) (kappa E f A₁ sA')
        (kappa E f B₁ sB'))).chartLevel _
      (A.identification.prod (d.along f) (kappa E f A₁ sA') (kappa E f B₁ sB')
        (I.image (idxEquiv A f A₁ sA')) (J.image (idxEquiv A f B₁ sB'))
        (chartSpace A f A₁ sA' I y.1, chartSpace A f B₁ sB' J y.2)) ≤
      ⟨prodStratum E.X (d.along f) (kappa E f A₁ sA) (kappa E f B₁ sB),
        prodStratum_mono E.X (d.along f) ((kappa E f A₁).monotone hA)
          ((kappa E f B₁).monotone hB)⟩ :=
    le_of_eq_of_le (α := E.X.Strata (T.along f))
      (A.identification.prod_level (d.along f) (kappa E f A₁ sA') (kappa E f B₁ sB') _ _
        (chartSpace A f A₁ sA' I y.1, chartSpace A f B₁ sB' J y.2))
      (prodStratum_mono E.X (d.along f) h₁' h₂')
  refine heq_of_chartSpace A f T rfl (heq_of_eq ?_) ?_
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun c _ => by
      rcases c with a | b <;> exact cornerIndex_ext _ _ rfl HEq.rfl
  refine (prodChart_heq' A f d sA sB _ _ _).trans (HEq.trans
    (prod_congr A (d.along f) rfl rfl (heq_of_eq (restr_image_eq A f A₁ sA sA' hA I).symm)
      (heq_of_eq (restr_image_eq A f B₁ sB sB' hB J).symm)
      (restrChart_heq A f A₁ sA sA' hA I ⟨y.1, h₁⟩)
      (restrChart_heq A f B₁ sB sB' hB J ⟨y.2, h₂⟩)) (HEq.trans
    (A.identification.prod_restr (d.along f) (kappa E f A₁ sA) (kappa E f A₁ sA')
      (kappa E f B₁ sB) (kappa E f B₁ sB') ((kappa E f A₁).monotone hA)
      ((kappa E f B₁).monotone hB) _ _
      (chartSpace A f A₁ sA' I y.1, chartSpace A f B₁ sB' J y.2) h₁' h₂' hz')
    (HEq.trans ?_ (restrChart_heq A f T _ _ _ _ _).symm)))
  refine restr_congr A _ (kappa_prodStratum (E := E) f d sA sB).symm
    (kappa_prodStratum (E := E) f d sA' sB').symm _ _ ?_
    (prodChart_heq' A f d sA' sB' I J y).symm _ _
  rw [disjSum_image_map, Finset.image_image, Finset.image_image]
  refine image_heq (kappa_prodStratum (E := E) f d sA' sB').symm (I.disjSum J) _ _ ?_ ?_
  · rintro (a | b)
    · refine (prodIdxAt_inl_val A (d.along f) _ _ _ rfl _).trans ?_
      exact (toSlot_ofLeft f d a.1.1).symm
    · refine (prodIdxAt_inr_val A (d.along f) _ _ _ rfl _).trans ?_
      exact (toSlot_ofRight f d b.1.1).symm
  · rintro (a | b)
    · refine (prodIdxAt_inl_heq A (d.along f) _ _ _ rfl _).trans ?_
      exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inl_heq A f d sA' sB' a).symm
    · refine (prodIdxAt_inr_heq A (d.along f) _ _ _ rfl _).trans ?_
      exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inr_heq A f d sA' sB' b).symm

theorem identification_face_face {T X Y' V : FlowTriple (Generators.pullback f P)}
    (a : FaceDatum T X) (b : FaceDatum T Y') (c : FaceDatum X V) (e : FaceDatum Y' V)
    (h1 : a.k.val < b.k.val) (h2 : c.k.val = b.k.val - 1) (h3 : e.k.val = a.k.val)
    (s : (diagram E f).toFlowCategoryDiagram.X.Strata V) (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) V s))
    (y : (chartAtlas A f V s).atlas.charts.space I) :
    HEq (faceChart A f a _ _ (faceChart A f c s I y))
      (faceChart A f b _ _ (faceChart A f e s I y)) := by
  refine heq_of_chartSpace A f T (faceStratum_faceStratum (diagram E f).toFlowCategoryDiagram.X a b c e h1 h2 h3 s) ?_ ?_
  · rw [Finset.image_image, Finset.image_image]
    exact image_heq (faceStratum_faceStratum (diagram E f).toFlowCategoryDiagram.X a b c e h1 h2 h3 s) I _ _
      (fun x => ofFace_ofFace a b c e h1 h2 h3 x.1.1)
      (fun x => (cast_heq _ _).trans ((cast_heq _ _).trans
        ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
  refine (faceChart_heq' A f a _ _ _).trans (HEq.trans
    (face_congr A (a.along f) (kappa_faceStratum (E := E) f c s) ?_ (faceChart_heq' A f c s I y))
    (HEq.trans (A.identification.face_face (a.along f) (b.along f) (c.along f) (e.along f) h1 h2
      h3 (kappa E f V s) _ (chartSpace A f V s I y)) (HEq.trans
    (face_congr A (b.along f) (kappa_faceStratum (E := E) f e s).symm ?_
      (faceChart_heq' A f e s I y).symm) (faceChart_heq' A f b _ _ _).symm)))
  · simp only [Finset.image_image]
    exact image_heq (kappa_faceStratum (E := E) f c s) I _ _
      (fun x => toSlot_ofFace f c x.1.1)
      (fun x => (idx_faceIdx_heq A f c s x).trans
        ((idxEquiv_heq A f V s x).symm.trans (cast_heq _ _).symm))
  · simp only [Finset.image_image]
    exact image_heq (kappa_faceStratum (E := E) f e s).symm I _ _
      (fun x => (toSlot_ofFace f e x.1.1).symm)
      (fun x => (cast_heq _ _).trans ((idxEquiv_heq _ _ _ _ _).trans
          (idx_faceIdx_heq A f e s x).symm))

theorem identification_prod_face_left {T A₁ B₁ A₁' T' : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (e : FaceDatum A₁ A₁') (d' : ProdDatum T' A₁' B₁)
    (e' : FaceDatum T T') (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁') (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁' sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (y : (chartAtlas A f A₁' sA).atlas.charts.space I ×
      (chartAtlas A f B₁ sB).atlas.charts.space J) :
    HEq (prodChart A f d _ sB _ J (faceChart A f e sA I y.1, y.2))
      (faceChart A f e' _ _ (prodChart A f d' sA sB I J y)) := by
  have hs := prodStratum_faceStratum_left (diagram E f).toFlowCategoryDiagram.X d e d' e' h1 h2 sA sB
  have hI : ∀ I₀ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁' sA),
      (I₀.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) e sA)).disjSum J =
        (I₀.disjSum J).image (Sum.map (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) e sA) id) := fun I₀ => by
    rw [← disjSum_image_map, Finset.image_id]
  refine heq_of_chartSpace A f T hs ?_ ?_
  · rw [hI, Finset.image_image, Finset.image_image]
    refine image_heq hs (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact ofLeft_ofFace d e d' e' h1 a.1.1
      · exact ofRight_ofFace_left d e d' e' h1 h2 b.1.1
    · rintro (a | b)
      · exact (cast_heq _ _).trans ((cast_heq _ _).trans
          ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      · exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  refine (prodChart_heq' A f d _ sB _ _ _).trans (HEq.trans
    (prod_congr A (d.along f) (kappa_faceStratum (E := E) f e sA) rfl ?_ HEq.rfl
      (faceChart_heq' A f e sA I y.1) HEq.rfl)
    (HEq.trans (A.identification.prod_face_left (d.along f) (e.along f) (d'.along f)
      (e'.along f) h1 h2 (kappa E f A₁' sA) (kappa E f B₁ sB) _ _
      (chartSpace A f A₁' sA I y.1, chartSpace A f B₁ sB J y.2)) (HEq.trans
    (face_congr A (e'.along f) (kappa_prodStratum (E := E) f d' sA sB).symm ?_
      (prodChart_heq' A f d' sA sB I J y).symm) (faceChart_heq' A f e' _ _ _).symm)))
  · rw [Finset.image_image, Finset.image_image]
    exact image_heq (kappa_faceStratum (E := E) f e sA) I _ _
      (fun x => toSlot_ofFace f e x.1.1)
      (fun x => (idx_faceIdx_heq A f e sA x).trans
        ((idxEquiv_heq A f A₁' sA x).symm.trans (cast_heq _ _).symm))
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq (kappa_prodStratum (E := E) f d' sA sB).symm (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · refine (prodIdxAt_inl_val A (d'.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofLeft f d' a.1.1).symm
      · refine (prodIdxAt_inr_val A (d'.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofRight f d' b.1.1).symm
    · rintro (a | b)
      · refine (prodIdxAt_inl_heq A (d'.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inl_heq A f d' sA sB a).symm
      · refine (prodIdxAt_inr_heq A (d'.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inr_heq A f d' sA sB b).symm

theorem identification_prod_face_right {T A₁ B₁ B₁' T' : FlowTriple (Generators.pullback f P)}
    (d : ProdDatum T A₁ B₁) (e : FaceDatum B₁ B₁') (d' : ProdDatum T' A₁ B₁')
    (e' : FaceDatum T T') (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val)
    (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁' sB))
    (y : (chartAtlas A f A₁ sA).atlas.charts.space I ×
      (chartAtlas A f B₁' sB).atlas.charts.space J) :
    HEq (prodChart A f d sA _ I _ (y.1, faceChart A f e sB J y.2))
      (faceChart A f e' _ _ (prodChart A f d' sA sB I J y)) := by
  have hs := prodStratum_faceStratum_right (diagram E f).toFlowCategoryDiagram.X d e d' e' h1 h2 sA sB
  have hJ : ∀ J₀ : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁' sB),
      I.disjSum (J₀.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) e sB)) =
        (I.disjSum J₀).image (Sum.map id (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) e sB)) := fun J₀ => by
    rw [← disjSum_image_map, Finset.image_id]
  refine heq_of_chartSpace A f T hs ?_ ?_
  · rw [hJ, Finset.image_image, Finset.image_image]
    refine image_heq hs (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact ofLeft_ofFace_right d e d' e' h1 h2 a.1.1
      · exact ofRight_ofFace d e d' e' h1 h2 b.1.1
    · rintro (a | b)
      · exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
      · exact (cast_heq _ _).trans ((cast_heq _ _).trans
          ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  refine (prodChart_heq' A f d sA _ _ _ _).trans (HEq.trans
    (prod_congr A (d.along f) rfl (kappa_faceStratum (E := E) f e sB) HEq.rfl ?_ HEq.rfl
      (faceChart_heq' A f e sB J y.2))
    (HEq.trans (A.identification.prod_face_right (d.along f) (e.along f) (d'.along f)
      (e'.along f) h1 h2 (kappa E f A₁ sA) (kappa E f B₁' sB) _ _
      (chartSpace A f A₁ sA I y.1, chartSpace A f B₁' sB J y.2)) (HEq.trans
    (face_congr A (e'.along f) (kappa_prodStratum (E := E) f d' sA sB).symm ?_
      (prodChart_heq' A f d' sA sB I J y).symm) (faceChart_heq' A f e' _ _ _).symm)))
  · rw [Finset.image_image, Finset.image_image]
    exact image_heq (kappa_faceStratum (E := E) f e sB) J _ _
      (fun x => toSlot_ofFace f e x.1.1)
      (fun x => (idx_faceIdx_heq A f e sB x).trans
        ((idxEquiv_heq A f B₁' sB x).symm.trans (cast_heq _ _).symm))
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq (kappa_prodStratum (E := E) f d' sA sB).symm (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · refine (prodIdxAt_inl_val A (d'.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofLeft f d' a.1.1).symm
      · refine (prodIdxAt_inr_val A (d'.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofRight f d' b.1.1).symm
    · rintro (a | b)
      · refine (prodIdxAt_inl_heq A (d'.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inl_heq A f d' sA sB a).symm
      · refine (prodIdxAt_inr_heq A (d'.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inr_heq A f d' sA sB b).symm

theorem disjSum_sumAssoc {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (I : Finset α) (J : Finset β) (K : Finset γ) :
    I.disjSum (J.disjSum K) = ((I.disjSum J).disjSum K).image (Equiv.sumAssoc α β γ) := by
  ext (a | b | c) <;> simp

theorem identification_prod_assoc {T T₁ T₂ A₁ B₁ C₁ : FlowTriple (Generators.pullback f P)}
    (d₁ : ProdDatum T₁ A₁ B₁) (d₂ : ProdDatum T T₁ C₁) (d₃ : ProdDatum T₂ B₁ C₁)
    (d₄ : ProdDatum T A₁ T₂) (sA : (diagram E f).toFlowCategoryDiagram.X.Strata A₁) (sB : (diagram E f).toFlowCategoryDiagram.X.Strata B₁) (sC : (diagram E f).toFlowCategoryDiagram.X.Strata C₁)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) A₁ sA))
    (J : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) B₁ sB))
    (K : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) C₁ sC))
    (x : (chartAtlas A f A₁ sA).atlas.charts.space I)
    (y : (chartAtlas A f B₁ sB).atlas.charts.space J)
    (z : (chartAtlas A f C₁ sC).atlas.charts.space K) :
    HEq (prodChart A f d₂ _ sC _ K (prodChart A f d₁ sA sB I J (x, y), z))
      (prodChart A f d₄ sA _ I _ (x, prodChart A f d₃ sB sC J K (y, z))) := by
  have hs := prodStratum_assoc (diagram E f).toFlowCategoryDiagram.X d₁ d₂ d₃ d₄ sA sB sC
  refine heq_of_chartSpace A f T hs ?_ ?_
  · have eL : ((I.disjSum J).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d₁ sA sB)).disjSum K =
        ((I.disjSum J).disjSum K).image
          (Sum.map (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d₁ sA sB) id) := by
      rw [← disjSum_image_map, Finset.image_id]
    have eR : I.disjSum ((J.disjSum K).image (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d₃ sB sC)) =
        (I.disjSum (J.disjSum K)).image
          (Sum.map id (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d₃ sB sC)) := by
      rw [← disjSum_image_map, Finset.image_id]
    rw [eL, eR, disjSum_sumAssoc, Finset.image_image, Finset.image_image, Finset.image_image]
    refine image_heq hs ((I.disjSum J).disjSum K) _ _ ?_ ?_
    · rintro ((a | b) | c)
      · exact ofLeft_ofLeft d₁ d₂ d₄ a.1.1
      · exact ofRight_ofLeft d₁ d₂ d₃ d₄ b.1.1
      · exact ofRight_ofRight d₁ d₂ d₃ d₄ c.1.1
    · rintro ((a | b) | c)
      · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      · exact (cast_heq _ _).trans ((cast_heq _ _).trans
          ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      · exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  refine (prodChart_heq' A f d₂ _ sC _ _ _).trans (HEq.trans
    (prod_congr A (d₂.along f) (kappa_prodStratum (E := E) f d₁ sA sB) rfl ?_ HEq.rfl
      (prodChart_heq' A f d₁ sA sB I J (x, y)) HEq.rfl)
    (HEq.trans (A.identification.prod_assoc (d₁.along f) (d₂.along f) (d₃.along f)
      (d₄.along f) (kappa E f A₁ sA) (kappa E f B₁ sB) (kappa E f C₁ sC) _ _ _
      (chartSpace A f A₁ sA I x) (chartSpace A f B₁ sB J y) (chartSpace A f C₁ sC K z))
    (HEq.trans
      (prod_congr A (d₄.along f) rfl (kappa_prodStratum (E := E) f d₃ sB sC).symm HEq.rfl ?_
        HEq.rfl (prodChart_heq' A f d₃ sB sC J K (y, z)).symm)
      (prodChart_heq' A f d₄ sA (prodStratum (diagram E f).X d₃ sB sC) I
        ((J.disjSum K).image
          (prodIdx (D := (diagram E f).toFlowCategoryDiagram) (index A f) d₃ sB sC))
        (x, prodChart A f d₃ sB sC J K (y, z))).symm)))
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq (kappa_prodStratum (E := E) f d₁ sA sB) (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact toSlot_ofLeft f d₁ a.1.1
      · exact toSlot_ofRight f d₁ b.1.1
    · rintro (a | b)
      · exact (idx_prodIdx_inl_heq A f d₁ sA sB a).trans
          ((idxEquiv_heq A f A₁ sA a).symm.trans (cast_heq _ _).symm)
      · exact (idx_prodIdx_inr_heq A f d₁ sA sB b).trans
          ((idxEquiv_heq A f B₁ sB b).symm.trans (cast_heq _ _).symm)
  · rw [disjSum_image_map, Finset.image_image, Finset.image_image]
    refine image_heq (kappa_prodStratum (E := E) f d₃ sB sC).symm (J.disjSum K) _ _ ?_ ?_
    · rintro (a | b)
      · refine (prodIdxAt_inl_val A (d₃.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofLeft f d₃ a.1.1).symm
      · refine (prodIdxAt_inr_val A (d₃.along f) _ _ _ rfl _).trans ?_
        exact (toSlot_ofRight f d₃ b.1.1).symm
    · rintro (a | b)
      · refine (prodIdxAt_inl_heq A (d₃.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inl_heq A f d₃ sB sC a).symm
      · refine (prodIdxAt_inr_heq A (d₃.along f) _ _ _ rfl _).trans ?_
        exact (idxEquiv_heq _ _ _ _ _).trans
          (idx_prodIdx_inr_heq A f d₃ sB sC b).symm

/-- The identifications (i)–(iii) of `f*A`. -/
def identification : CornerIdentification (cornerAtlas A f) where
  restr := restrChart A f
  face := fun d s I => faceChart A f d s I
  prod := fun d sA sB I J => prodChart A f d sA sB I J
  restr_isRestriction := restrChart_isRestriction A f
  restr_level := fun t s s' h I y => restrChart_level A f t s s' h I y
  face_isRestriction := fun d s => faceChart_isRestriction A f d s
  face_level := fun d s I y => faceChart_level A f d s I y
  prod_isRestrictionOfProd := fun d sA sB => prodChart_isRestrictionOfProd A f d sA sB
  prod_level := fun d sA sB I J y => prodChart_level A f d sA sB I J y
  restr_trans := identification_restr_trans A f
  face_restr := fun d s s' h I y hy hz => identification_face_restr A f d s s' h I y hy hz
  prod_restr := fun d sA sA' sB sB' hA hB I J y h₁ h₂ hz =>
    identification_prod_restr A f d sA sA' sB sB' hA hB I J y h₁ h₂ hz
  face_face := fun a b c e h1 h2 h3 s I y => identification_face_face A f a b c e h1 h2 h3 s I y
  prod_face_left := fun d e d' e' h1 h2 sA sB I J y =>
    identification_prod_face_left A f d e d' e' h1 h2 sA sB I J y
  prod_face_right := fun d e d' e' h1 h2 sA sB I J y =>
    identification_prod_face_right A f d e d' e' h1 h2 sA sB I J y
  prod_assoc := fun d₁ d₂ d₃ d₄ sA sB sC I J K x y z =>
    identification_prod_assoc A f d₁ d₂ d₃ d₄ sA sB sC I J K x y z

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

end
