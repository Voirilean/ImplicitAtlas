import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.LocalWord.Main
/-! Pardon §7.1. Restriction of an elementary multiplication to a block.
We use the same endpoint-aware transport convention as
FModuleDiamond.ProdProd.Disjoint.Components, here with different ambient triples. -/
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

namespace FModule.BlockProduct
open FlowFactors Coarsens TensorBlocks
/- Equality with both endpoints specified. The hom family need not be injective. -/
private def Same {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  X = X' ∧ Y = Y' ∧ HEq f g

private def Transport {X Y : C} (f : X ⟶ Y) : Prop := ∃ e : X = Y, f = eqToHom e

section Maps
variable {X Y X' Y' A B : C}

omit [MonoidalCategory C] in
private theorem Same.trans {f : X ⟶ Y} {g : X' ⟶ Y'} {h : A ⟶ B}
    (e : Same f g) (k : Same g h) : Same f h :=
  ⟨e.1.trans k.1, e.2.1.trans k.2.1, e.2.2.trans k.2.2⟩

omit [MonoidalCategory C] in
private theorem Same.symm {f : X ⟶ Y} {g : X' ⟶ Y'} (e : Same f g) : Same g f :=
  ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩

omit [MonoidalCategory C] in
private theorem Same.tr {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : Same f g) (k : Transport g) : Transport f := by
  obtain ⟨rfl,rfl,h⟩ := e
  exact (eq_of_heq h).symm ▸ k

end Maps
private theorem eq_mpr_heq {A B : Sort u} (e : A = B) (b : B) : HEq (e.mpr b) b := by cases e; rfl
private theorem pickYes {p : Prop} {m : Decidable p → Sort u} {d : Decidable p}
    {no : ∀ h, m (.isFalse h)} {yes : ∀ h, m (.isTrue h)} (h : p) :
    HEq (Decidable.casesOn (motive := m) d no yes) (yes h) := by
  cases d <;> first | contradiction | rfl

private theorem pickNo {p : Prop} {m : Decidable p → Sort u} {d : Decidable p}
    {no : ∀ h, m (.isFalse h)} {yes : ∀ h, m (.isTrue h)} (h : ¬ p) :
    HEq (Decidable.casesOn (motive := m) d no yes) (no h) := by
  cases d <;> first | contradiction | rfl


section Slots
variable (W : FModule C P) {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsProd}
    (p : c.ProductPosition h)

private theorem off (i : Fin b.m) (hi : i ≠ p.slot) : Transport (W.productComponent p i) := by
  by_cases lt : i < p.slot
  · exact Same.tr (g := eqToHom (congrArg W.obj (p.before i lt).symm))
      ⟨by simp [pairFam, lt],rfl,by
        unfold FModule.productComponent
        simp only [id_eq]
        apply HEq.trans (pickYes lt)
        exact eq_mpr_heq _ _⟩ ⟨_,rfl⟩
  · have gt : p.slot < i := lt_of_le_of_ne (le_of_not_gt lt) hi.symm
    exact Same.tr (g := eqToHom (congrArg W.obj (p.after i gt).symm))
      ⟨by simp [pairFam,lt,hi],rfl,by
        unfold FModule.productComponent
        simp only [id_eq]
        apply HEq.trans (pickNo lt)
        apply HEq.trans (eq_mpr_heq _ _)
        apply HEq.trans (pickNo hi)
        exact eq_mpr_heq _ _⟩ ⟨_,rfl⟩

private theorem onSlot : Same (W.productComponent p p.slot) (W.toFModuleData.prodMap p.datum) := by
  refine ⟨by simp [pairFam],rfl,?_⟩
  unfold FModule.productComponent
  simp only [id_eq]
  apply HEq.trans (pickNo (lt_irrefl _))
  apply HEq.trans (eq_mpr_heq _ _)
  apply HEq.trans (pickYes rfl)
  exact eq_mpr_heq _ _

private theorem maps {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B)
    (d' : ProdDatum T' A' B') (t0 : T = T') (a0 : A = A') (b0 : B = B')
    (cut : d.k.val = d'.k.val) (mid : (⟨_,d.q⟩ : P.total) = ⟨_,d'.q⟩) :
    Same (W.toFModuleData.prodMap d) (W.toFModuleData.prodMap d') := by
  subst T' A' B'
  have k : d.k = d'.k := Fin.ext cut
  have dd : d = d' := by
    cases d
    cases d'
    cases k
    cases eq_of_heq (Sigma.mk.inj_iff.mp mid).2
    rfl
  subst d'
  exact ⟨rfl,rfl,HEq.rfl⟩

private theorem matchSlots {t' : FlowTriple P} {a' b' : FlowFactors t'} {c' : Coarsens a' b'} {h' : c'.IsProd}
    (q : c'.ProductPosition h') (i : Fin b.m) (hi : i = p.slot)
    (t0 : b.factor p.slot = b'.factor q.slot)
    (a0 : a.factor (p.slot.castSucc.cast h.1) = a'.factor (q.slot.castSucc.cast h'.1))
    (b0 : a.factor (p.slot.succ.cast h.1) = a'.factor (q.slot.succ.cast h'.1))
    (mid : (⟨_,a.label (p.slot.succ.cast h.1).castSucc⟩ : P.total) =
      ⟨_,a'.label (q.slot.succ.cast h'.1).castSucc⟩) :
    Same (W.productComponent p i) (W.productComponent q q.slot) := by
  subst i
  exact (onSlot W p).trans ((maps W p.datum q.datum t0 a0 b0
    (p.cut.trans ((congrArg FlowTriple.n a0).trans q.cut.symm))
    (p.middle.trans (mid.trans q.middle.symm))).trans (onSlot W q).symm)
end Slots

section TransportLaws
variable {X Y A B D E : C}

omit [MonoidalCategory C] in
private theorem Same.comp {f : X ⟶ Y} {g : A ⟶ B} {f' : Y ⟶ D} {g' : B ⟶ E}
    (e : Same f g) (h : Same f' g') : Same (f ≫ f') (g ≫ g') := by
  obtain ⟨rfl,rfl,u⟩ := e
  obtain ⟨_,rfl,v⟩ := h
  rw [eq_of_heq u, eq_of_heq v]
  exact ⟨rfl,rfl,HEq.rfl⟩

omit [MonoidalCategory C] in
private theorem pad (r : A = X) (s : Y = B) (f : X ⟶ Y) :
    Same (eqToHom r ≫ f ≫ eqToHom s) f := by
  subst A B
  simp [Same]

omit [MonoidalCategory C] in
private theorem pre (r : A = X) (f : X ⟶ Y) : Same (eqToHom r ≫ f) f := by
  subst A
  simp [Same]

omit [MonoidalCategory C] in
private theorem pass {f : X ⟶ Y} {g : A ⟶ B} (h : Y = B)
    (u : Transport f) (v : Transport g) : Same f g := by
  obtain ⟨rfl,rfl⟩ := u
  obtain ⟨rfl,rfl⟩ := v
  subst A
  simp [Same]

private theorem map_same {m n : ℕ} (h : n = m)
    {X Y : Fin m → C} {A B : Fin n → C}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, A i ⟶ B i)
    (e : ∀ i, Same (f (i.cast h)) (g i)) :
    Same (tensorFamMap m f) (tensorFamMap n g) := by
  subst m
  have ea : X = A := funext fun i => (e i).1
  have eb : Y = B := funext fun i => (e i).2.1
  subst A B
  have ef : f = g := funext fun i => eq_of_heq (e i).2.2
  subst g
  exact ⟨rfl,rfl,HEq.rfl⟩

private theorem pair_same {m n : ℕ} (h : n = m)
    (X : Fin (m+1) → C) (A : Fin (n+1) → C) (k : Fin m) (l : Fin n)
    (hk : k.val = l.val)
    (e : ∀ j, X (j.cast (congrArg Nat.succ h)) = A j) :
    Same (tensorPair m X k) (tensorPair n A l) := by
  subst m
  have ex : X = A := funext e
  have kl : k = l := Fin.ext hk
  subst A l
  exact ⟨rfl,rfl,HEq.rfl⟩

private theorem map_tr {n : ℕ} {X Y : Fin n → C} (f : ∀ i, X i ⟶ Y i)
    (h : ∀ i, Transport (f i)) : Transport (tensorFamMap n f) := by
  choose e he using h
  rw [funext he]
  exact ⟨_, tensorFamMap_eqToHom e⟩
end TransportLaws

variable (W : FModule C P) {a b d : FlowFactors t}
set_option maxHeartbeats 1800000

private theorem component (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (i : Fin d.m) (B : c.Block i) (A : (e.trans c).Block i)
    (q : Coarsens A.word B.word) (hq : q.IsProd)
    (hp : c.cut i.val + (q.productPosition hq).slot.val = (e.productPosition he).slot.val)
    (j : Fin B.word.m) :
    Same (W.productComponent (e.productPosition he) (c.sourceIndex i (j.cast B.size)))
      (W.productComponent (q.productPosition hq) j) := by
  let p := e.productPosition he
  let l := q.productPosition hq
  have h0 : (e.trans c).cut i.val = c.cut i.val := by
    have h1 : c.cut i.val = (c.ιa i.castSucc).val := c.cut_at i.castSucc
    have h2 : (e.trans c).cut i.val = (e.ιa (c.ιa i.castSucc)).val :=
      (e.trans c).cut_at i.castSucc
    rw [h2, p.skip, if_pos (by change _ ≤ (e.productPosition he).slot.val; omega), h1]
  by_cases h : j = l.slot
  · subst j
    have hslot : c.sourceIndex i (l.slot.cast B.size) = p.slot := Fin.ext hp
    have hl : (e.trans c).sourceIndex i ((l.slot.castSucc.cast hq.1).cast A.size) =
        p.slot.castSucc.cast he.1 := by
      apply Fin.ext
      change (e.trans c).cut i.val + l.slot.val = p.slot.val
      rw [h0]
      exact hp
    have hr : (e.trans c).sourceIndex i ((l.slot.succ.cast hq.1).cast A.size) =
        p.slot.succ.cast he.1 := by
      apply Fin.ext
      change (e.trans c).cut i.val + (l.slot.val + 1) = p.slot.val + 1
      rw [h0, ← Nat.add_assoc]
      exact congrArg Nat.succ hp
    refine matchSlots W p l _ hslot ?_ ?_ ?_ ?_
    · exact ((B.factors l.slot).trans (congrArg b.factor hslot)).symm
    · exact ((A.factors _).trans (congrArg a.factor hl)).symm
    · exact ((A.factors _).trans (congrArg a.factor hr)).symm
    · exact (A.labels _ _ (congrArg Fin.val hr.symm)).symm
  · have hn : c.sourceIndex i (j.cast B.size) ≠ p.slot := by
      intro hh
      exact h (Fin.ext (Nat.add_left_cancel ((congrArg Fin.val hh).trans hp.symm)))
    exact pass (congrArg W.obj (B.factors j).symm) (off W p _ hn) (off W l j h)

omit [MonoidalCategory C] in
private theorem rebase {X Y U A B D : C} (g : X ⟶ Y) (f : Y ⟶ U)
    (u : A ⟶ B) (h : Same (g ≫ f) u) (r : U = B) (s : X = A)
    (v : B ⟶ D) (w : A ⟶ D) (hw : u ≫ v = w) :
    g ≫ f ≫ eqToHom r ≫ v = eqToHom s ≫ w := by
  have h' := h.comp (pre r v)
  rw [Category.assoc, hw] at h'
  exact eq_of_heq (h'.trans (pre s w).symm).2.2

private theorem unchanged {t' : FlowTriple P} {x y : FlowFactors t'}
    {X Y U : C} (g : X ⟶ Y) (f : Y ⟶ U)
    (r : U = W.tensorFactors y) (s : X = W.tensorFactors x) (h : x = y)
    (hg : Transport g) (hf : Transport f) :
    g ≫ f ≫ eqToHom r ≫ W.compose y = eqToHom s ≫ W.compose x := by
  subst y
  obtain ⟨rfl,rfl⟩ := hg
  obtain ⟨rfl,rfl⟩ := hf
  simp

end FModule.BlockProduct
namespace FModule
open BlockProduct FlowFactors TensorBlocks

/-- Pardon (7.1.1), (7.1.6). Restrict a multiplication to one retained
interval before evaluating its word. Outside the interval only transports
remain. Inside we see the actual local elementary multiplication. -/
theorem product_block_component (W : FModule C P) {a b d : FlowFactors t} (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (i : Fin d.m) (g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val)
    (hg : ((∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val,
          g = eqToHom r) ∧
        ((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val)) ∨
      (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g = eqToHom r ≫ tensorPair (c.width i)
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s)) :
    g ≫ tensorFamMap (c.width i)
        (X := fun k => χ (c.sourceIndex i k).val)
        (Y := fun k => W.blockEntry b (c.sourceIndex i k).val)
        (fun k => eqToHom (hχ (c.sourceIndex i k)).symm ≫
          (W.productComponent (e.productPosition he)) (c.sourceIndex i k) ≫ eqToHom (W.blockEntry_at b (c.sourceIndex i k)).symm) ≫
      eqToHom (W.block_tensor c i (B i)) ≫ W.compose (B i).word =
    eqToHom (W.block_tensor (e.trans c) i (A i)) ≫ W.compose (A i).word :=
  by
  let p := e.productPosition he
  let F : ∀ k : Fin (c.width i), χ (c.sourceIndex i k).val ⟶
      W.blockEntry b (c.sourceIndex i k).val := fun k =>
    eqToHom (hχ (c.sourceIndex i k)).symm ≫
      W.productComponent p (c.sourceIndex i k) ≫
        eqToHom (W.blockEntry_at b (c.sourceIndex i k)).symm
  have sameF (k) : Same (F k) (W.productComponent p (c.sourceIndex i k)) :=
    pad _ _ _
  have outside (j : Fin (c.width i)) (h : p.slot.val < c.cut i.val ∨
      c.cut (i.val+1) ≤ p.slot.val) : c.sourceIndex i j ≠ p.slot := by
    have hj := j.isLt
    unfold Coarsens.width at hj
    intro eq
    have hv : c.cut i.val + j.val = p.slot.val := congrArg Fin.val eq
    omega
  rcases e.product_block_word he c B A i with ⟨hout,hword⟩ | ⟨q,hq,hpos⟩
  · rcases hg with ⟨htr,_⟩ | ⟨k,hk,_⟩
    · exact unchanged W g (tensorFamMap (c.width i) F) (W.block_tensor c i (B i))
        (W.block_tensor (e.trans c) i (A i)) hword htr
        (map_tr F (fun k => (sameF k).tr (off W p _ (outside k hout))))
    · exact False.elim (outside k hout (Fin.ext hk))
  · let l := q.productPosition hq
    rcases hg with ⟨_,hout⟩ | ⟨k,hk,r,s,hg⟩
    · exact False.elim (outside (l.slot.cast (B i).size) hout (Fin.ext hpos))
    let X : Fin (c.width i + 1) → C :=
      fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)
    let Y : Fin ((B i).word.m + 1) → C :=
      fun j => W.obj ((A i).word.factor (j.cast hq.1))
    have hX (j : Fin ((B i).word.m+1)) :
        X (j.cast (congrArg Nat.succ (B i).size)) = Y j := by
      let z := (e.trans c).sourceIndex i ((j.cast hq.1).cast (A i).size)
      exact (W.blockEntry_at a z).trans (congrArg W.obj ((A i).factors _).symm)
    have hpair : Same g (tensorPair (B i).word.m Y l.slot) := by
      rw [hg]
      exact (pad r s _).trans (pair_same (B i).size X Y k l.slot
        (Nat.add_left_cancel (hk.trans hpos.symm)) hX)
    have hm := map_same (B i).size F (W.productComponent l)
      (fun j => (sameF _).trans (component W e he c i (B i) (A i) q hq hpos j))
    have hu : Same (g ≫ tensorFamMap (c.width i) F) (W.elemStep q (Or.inl hq)) := by
      rw [W.elemStep_prod _ l]
      exact (hpair.comp hm).trans (pre (tensorFam_cast hq.1
        (fun j => W.obj ((A i).word.factor j))) _).symm
    exact rebase g (tensorFamMap (c.width i) F) _ hu
      (W.block_tensor c i (B i)) (W.block_tensor (e.trans c) i (A i))
      _ _ (W.elemStep_compose q (Or.inl hq))

end FModule
end ImplicitAtlas.Full.FA
end
