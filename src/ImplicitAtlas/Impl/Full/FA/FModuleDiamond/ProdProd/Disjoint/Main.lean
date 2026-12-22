import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Components
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Naturality
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Reassociation

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

set_option maxHeartbeats 1200000 in
/-- Pardon (7.1.6), disjoint product steps.  The slots refer to the original
ordered list, so the second contraction on the left has shifted by one. -/
theorem FModule.elemStep_prod_disjoint (W : FModule C P) {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val + 1 < (c₂.productPosition h₂).slot.val)
    {w : FlowFactors t}
    (d₁ : FlowFactors.Coarsens b₁ w) (e₁ : d₁.IsProd)
    (d₂ : FlowFactors.Coarsens b₂ w) (e₂ : d₂.IsProd)
    (left : (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val)
    (right : (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val) :
    W.elemStep c₁ (Or.inl h₁) ≫ W.elemStep d₁ (Or.inl e₁) =
      W.elemStep c₂ (Or.inl h₂) ≫ W.elemStep d₂ (Or.inl e₂) := by
  -- Identify the two ways of grouping the same four entries into two pairs.
  obtain ⟨H, r⟩ := Disjoint.pair_reassociate (fun i => W.obj (a.factor i)) h₁.1 h₂.1 e₁.1 e₂.1
    (c₁.productPosition h₁).slot (c₂.productPosition h₂).slot
    (d₁.productPosition e₁).slot (d₂.productPosition e₂).slot ord left right
  -- Pass the first component maps through the second grouping.
  obtain ⟨g₁, s₁, n₁⟩ := Disjoint.pair_natural e₁.1 (W.productComponent (c₁.productPosition h₁))
    (d₁.productPosition e₁).slot
  obtain ⟨g₂, s₂, n₂⟩ := Disjoint.pair_natural e₂.1 (W.productComponent (c₂.productPosition h₂))
    (d₂.productPosition e₂).slot
  have q := Disjoint.product_components W c₁ h₁ c₂ h₂ ord d₁ e₁ d₂ e₂ left right H g₁ g₂ s₁ s₂
  rw [W.elemStep_prod _ (c₁.productPosition h₁), W.elemStep_prod _ (c₂.productPosition h₂),
    W.elemStep_prod _ (d₁.productPosition e₁), W.elemStep_prod _ (d₂.productPosition e₂)]
  unfold FModule.productStep
  dsimp only
  simp only [Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, tensorFamMap_comp, tensorFamMap_comp]
  -- The slotwise transport is exactly the one from the reassociation square.
  rw [funext q, ← tensorFamMap_comp, tensorFamMap_eqToHom]
  rw [reassoc_of% r]

end ImplicitAtlas.Full.FA
end
