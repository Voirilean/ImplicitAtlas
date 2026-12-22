import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Terminal.Main

/-! Adjacent products in Pardon, Definition 7.1.4, (7.1.1) and (7.1.6).
The two contractions have the same suffix. We peel it off one factor at a
time until the last three factors carry the associativity square. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Adjacent

/-- Two adjacent products at an arbitrary slot, allowing any suffix. -/
theorem contract_adjacent (W : FModule C P) {n : ℕ}
    {X : Fin (n+2) → FlowTriple P} {Y₁ Y₂ : Fin (n+1) → FlowTriple P}
    {U : Fin n → FlowTriple P} (k : Fin n)
    (p : Slice X Y₁ k.castSucc) (q : Slice Y₁ U k)
    (r : Slice X Y₂ k.succ) (s : Slice Y₂ U k) :
    p.contract W ≫ q.contract W = r.contract W ≫ s.contract W := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    revert p q r s
    refine Fin.lastCases ?_ (fun i => ?_) k
    · exact fun p q r s => contract_adjacent_last W p q r s
    · intro p q r s
      obtain ⟨p', _, hp⟩ := contract_suffix W (k := i.castSucc) p
      obtain ⟨q', _, hq⟩ := contract_suffix W (k := i) q
      obtain ⟨r', _, hr⟩ := contract_suffix W (k := i.succ) r
      obtain ⟨s', _, hs⟩ := contract_suffix W (k := i) s
      rw [hp, hq, hr, hs, ← MonoidalCategory.tensor_comp,
        ← MonoidalCategory.tensor_comp, ih i p' q' r' s', eqToHom_trans, eqToHom_trans]

end Adjacent

open Adjacent

/-- The adjacent multiplication branch of the order-independence of (7.1.6).
All slots are breakpoint indices, even when their vertex values coincide. -/
theorem elemStep_prod_adjacent (W : FModule C P) {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val + 1 = (c₂.productPosition h₂).slot.val)
    {w : FlowFactors t}
    (d₁ : FlowFactors.Coarsens b₁ w) (e₁ : d₁.IsProd)
    (d₂ : FlowFactors.Coarsens b₂ w) (e₂ : d₂.IsProd)
    (left : (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val)
    (right : (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val) :
    W.elemStep c₁ (Or.inl h₁) ≫ W.elemStep d₁ (Or.inl e₁) =
      W.elemStep c₂ (Or.inl h₂) ≫ W.elemStep d₂ (Or.inl e₂) :=
by
  let k := (d₂.productPosition e₂).slot
  have hk : k.val = (c₁.productPosition h₁).slot.val := right
  have ha : w.m + 1 + 1 = a.m := (congrArg Nat.succ e₁.1).trans h₁.1
  obtain ⟨p, hp⟩ := slice_of_product W (c₁.productPosition h₁) ha e₁.1 k.castSucc hk
  obtain ⟨q, hq⟩ := slice_of_product W (d₁.productPosition e₁) e₁.1 rfl k
    (Nat.succ.inj ((congrArg Nat.succ hk).trans (ord.trans left.symm)))
  obtain ⟨r, hr⟩ := slice_of_product W (c₂.productPosition h₂) ha e₂.1 k.succ
    ((congrArg Nat.succ hk).trans ord)
  obtain ⟨s, hs⟩ := slice_of_product W (d₂.productPosition e₂) e₂.1 rfl k rfl
  simp only [eqToHom_refl, Category.comp_id] at hq hs
  rw [W.elemStep_prod _ (c₁.productPosition h₁), W.elemStep_prod _ (c₂.productPosition h₂),
    W.elemStep_prod _ (d₁.productPosition e₁), W.elemStep_prod _ (d₂.productPosition e₂),
    hq, hs, ← Category.assoc, hp, ← Category.assoc (W.productStep (c₂.productPosition h₂)),
    hr, Category.assoc, Category.assoc, contract_adjacent W k p q r s]

end ImplicitAtlas.Full.FA.FModule
end
