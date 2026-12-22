import ImplicitAtlas.Specs.Full.FA.FModuleStep

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

namespace Disjoint
open FlowFactors Coarsens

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

private theorem Transport.tensor {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : Transport f) (k : Transport g) : Transport (f ⊗ g) := by
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := k
  exact ⟨rfl, by simp⟩

omit [MonoidalCategory C] in
private theorem pass {f : X ⟶ Y} {g : X' ⟶ Y'} {u : A ⟶ X'} {v : Y ⟶ B}
    (e : Same f g) (l : Transport u) (r : Transport v) :
    Same (f ≫ v) (u ≫ g) := by
  obtain ⟨rfl,rfl⟩ := l
  obtain ⟨rfl,rfl⟩ := r
  obtain ⟨rfl,rfl,h⟩ := e
  simp [Same, eq_of_heq h]

omit [MonoidalCategory C] in
private theorem untouched {f : X ⟶ Y} {g : Y ⟶ A} {u : X' ⟶ Y'} {v : Y' ⟶ A}
    (ef : Transport f) (eg : Transport g) (eu : Transport u) (ev : Transport v) :
    Same (f ≫ g) (u ≫ v) := by
  obtain ⟨rfl,rfl⟩ := ef
  obtain ⟨rfl,rfl⟩ := eg
  obtain ⟨rfl,rfl⟩ := eu
  obtain ⟨rfl,rfl⟩ := ev
  simp [Same]

omit [MonoidalCategory C] in
private theorem finish {f : X ⟶ Y} {g : X' ⟶ Y} (h : X = X') (e : Same f g) :
    f = eqToHom h ≫ g := by
  subst X'
  simpa using eq_of_heq e.2.2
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

private theorem matchSlots {a' b' : FlowFactors t} {c' : Coarsens a' b'} {h' : c'.IsProd}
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

section Pair
variable {n : ℕ} {X Y : Fin (n+1) → C} {k i : Fin n}
   {f : ∀ j, X j ⟶ Y j} {g : pairFam X k i ⟶ pairFam Y k i}

private theorem before (lt : i < k) (e : HEq g (f i.castSucc)) : Same g (f i.castSucc) :=
  ⟨if_pos lt,if_pos lt,e⟩

private theorem after (lt : k < i) (e : HEq g (f i.succ)) : Same g (f i.succ) :=
  ⟨by simp [pairFam,not_lt.mpr lt.le, ne_of_gt lt],
   by simp [pairFam,not_lt.mpr lt.le, ne_of_gt lt],e⟩

private theorem grouped (hi : i = k) (e : HEq g (f i.castSucc ⊗ f i.succ))
    (l : Transport (f i.castSucc)) (r : Transport (f i.succ)) : Transport g :=
  Same.tr (g := f i.castSucc ⊗ f i.succ) ⟨by simp [pairFam,hi],by simp [pairFam,hi],e⟩
    (l.tensor r)
end Pair

private theorem sameLabel {a b : FlowFactors t} (c : Coarsens a b) (i : Fin a.m)
    (j : Fin b.m) (h : i.castSucc = c.ιa j.castSucc) :
    (⟨_,a.label i.castSucc⟩ : P.total) = ⟨_,b.label j.castSucc⟩ := by
  exact (congrArg (fun x => (⟨_,a.label x⟩ : P.total)) h).trans (c.label_comp _).symm

private theorem castVal {n m : ℕ} (h : n = m) (i : Fin n) : (i.cast h).val = i.val := rfl
private theorem castSuccVal {n : ℕ} (i : Fin n) : i.castSucc.val = i.val := rfl

set_option maxHeartbeats 1500000 in
/-- The two orders of disjoint products in (7.1.6) agree on each slot,
including the middle generators of both products. -/
theorem product_components (W : FModule C P) {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val + 1 < (c₂.productPosition h₂).slot.val)
    {w : FlowFactors t}
    (d₁ : FlowFactors.Coarsens b₁ w) (e₁ : d₁.IsProd)
    (d₂ : FlowFactors.Coarsens b₂ w) (e₂ : d₂.IsProd)
    (left : (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val)
    (right : (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val) :
    let p₁ := c₁.productPosition h₁
    let p₂ := c₂.productPosition h₂
    let q₁ := d₁.productPosition e₁
    let q₂ := d₂.productPosition e₂
    let X₁ := fun x : Fin (b₁.m+1) => W.obj (a.factor (x.cast h₁.1))
    let X₂ := fun x : Fin (b₂.m+1) => W.obj (a.factor (x.cast h₂.1))
    let Y₁' := fun x : Fin (w.m+1) => pairFam X₁ p₁.slot (x.cast e₁.1)
    let Y₂' := fun x : Fin (w.m+1) => pairFam X₂ p₂.slot (x.cast e₂.1)
    let Z₁' := fun x : Fin (w.m+1) => W.obj (b₁.factor (x.cast e₁.1))
    let Z₂' := fun x : Fin (w.m+1) => W.obj (b₂.factor (x.cast e₂.1))
    ∀ (H : pairFam Y₁' q₁.slot = pairFam Y₂' q₂.slot)
      (g₁ : ∀ i, pairFam Y₁' q₁.slot i ⟶ pairFam Z₁' q₁.slot i)
      (g₂ : ∀ i, pairFam Y₂' q₂.slot i ⟶ pairFam Z₂' q₂.slot i),
      (∀ i : Fin w.m,
          (i < q₁.slot → HEq (g₁ i) (W.productComponent p₁ (i.castSucc.cast e₁.1))) ∧
          (i = q₁.slot → HEq (g₁ i) (W.productComponent p₁ (i.castSucc.cast e₁.1) ⊗ W.productComponent p₁ (i.succ.cast e₁.1))) ∧
          (q₁.slot < i → HEq (g₁ i) (W.productComponent p₁ (i.succ.cast e₁.1)))) →
      (∀ i : Fin w.m,
          (i < q₂.slot → HEq (g₂ i) (W.productComponent p₂ (i.castSucc.cast e₂.1))) ∧
          (i = q₂.slot → HEq (g₂ i) (W.productComponent p₂ (i.castSucc.cast e₂.1) ⊗ W.productComponent p₂ (i.succ.cast e₂.1))) ∧
          (q₂.slot < i → HEq (g₂ i) (W.productComponent p₂ (i.succ.cast e₂.1)))) →
      ∀ i : Fin w.m,
        g₁ i ≫ W.productComponent q₁ i =
          eqToHom (congrFun H i) ≫ g₂ i ≫ W.productComponent q₂ i := by
  intro p₁ p₂ q₁ q₂ X₁ X₂ Y₁' Y₂' Z₁' Z₂' H g₁ g₂ s₁ s₂ i
  change p₁.slot.val + 1 < p₂.slot.val at ord
  change q₁.slot.val + 1 = p₂.slot.val at left
  change q₂.slot.val = p₁.slot.val at right
  have lt : q₂.slot < q₁.slot := Fin.lt_def.mpr (by omega)
  let f₁ : ∀ j, Y₁' j ⟶ Z₁' j := fun j => W.productComponent p₁ (j.cast e₁.1)
  let f₂ : ∀ j, Y₂' j ⟶ Z₂' j := fun j => W.productComponent p₂ (j.cast e₂.1)
  apply finish (congrFun H i)
  by_cases l : i = q₂.slot
  · subst i
    have same := before (f := f₁) (g := g₁ _) lt ((s₁ _).1 lt)
    have id₂ : Transport (g₂ q₂.slot) := by
      apply grouped (f := f₂) rfl ((s₂ _).2.1 rfl)
      · apply off
        simp only [ne_eq, Fin.ext_iff, castVal, castSuccVal]
        omega
      · apply off
        simp only [ne_eq, Fin.ext_iff, castVal, Fin.val_succ]
        omega
    refine pass (same.trans ?_) id₂ (off W q₁ _ lt.ne)
    apply matchSlots W p₁ q₂ (q₂.slot.castSucc.cast e₁.1) (Fin.ext right)
    · rw [q₁.before _ lt, show q₂.slot.castSucc.cast e₁.1 = p₁.slot from Fin.ext right]
    · rw [p₂.before _ (Fin.lt_def.mpr (show q₂.slot.val < p₂.slot.val by omega))]
      apply congrArg a.factor
      exact Fin.ext right.symm
    · rw [p₂.before _ (Fin.lt_def.mpr (show q₂.slot.val + 1 < p₂.slot.val by omega))]
      apply congrArg a.factor
      exact Fin.ext (congrArg Nat.succ right.symm)
    · apply sameLabel c₂
      apply Fin.ext
      rw [p₂.skip]
      simp only [castVal, castSuccVal, Fin.val_succ]
      split <;> omega
  by_cases r : i = q₁.slot
  · subst i
    have same := after (f := f₂) (g := g₂ _) lt ((s₂ _).2.2 lt)
    have id₁ : Transport (g₁ q₁.slot) := by
      apply grouped (f := f₁) rfl ((s₁ _).2.1 rfl)
      · apply off
        simp only [ne_eq, Fin.ext_iff, castVal, castSuccVal]
        omega
      · apply off
        simp only [ne_eq, Fin.ext_iff, castVal, Fin.val_succ]
        omega
    apply Same.symm
    refine pass (same.trans ?_) id₁ (off W q₂ _ lt.ne')
    apply matchSlots W p₂ q₁ (q₁.slot.succ.cast e₂.1) (Fin.ext left)
    · rw [q₂.after _ lt, show q₁.slot.succ.cast e₂.1 = p₂.slot from Fin.ext left]
    · rw [p₁.after _ (Fin.lt_def.mpr (show p₁.slot.val < q₁.slot.val by omega))]
      apply congrArg a.factor
      exact Fin.ext left.symm
    · rw [p₁.after _ (Fin.lt_def.mpr (show p₁.slot.val < q₁.slot.val + 1 by omega))]
      apply congrArg a.factor
      exact Fin.ext (congrArg Nat.succ left.symm)
    · apply sameLabel c₁
      apply Fin.ext
      rw [p₁.skip]
      simp only [castVal, castSuccVal, Fin.val_succ]
      split <;> omega
  refine untouched ?_ (off W q₁ i r) ?_ (off W q₂ i l)
  · rcases lt_or_gt_of_ne r with h|h
    · apply (before (f := f₁) (g := g₁ _) h ((s₁ _).1 h)).tr
      apply off
      exact fun e => l (Fin.ext ((congrArg Fin.val e).trans right.symm))
    · apply (after (f := f₁) (g := g₁ _) h ((s₁ _).2.2 h)).tr
      apply off
      simp only [ne_eq, Fin.ext_iff, castVal, Fin.val_succ]
      omega
  · rcases lt_or_gt_of_ne l with h|h
    · apply (before (f := f₂) (g := g₂ _) h ((s₂ _).1 h)).tr
      apply off
      simp only [ne_eq, Fin.ext_iff, castVal, castSuccVal]
      omega
    · apply (after (f := f₂) (g := g₂ _) h ((s₂ _).2.2 h)).tr
      apply off
      simp only [ne_eq, Fin.ext_iff, castVal, Fin.val_succ]
      omega

end Disjoint
end ImplicitAtlas.Full.FA
end
