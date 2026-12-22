import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.SameSlot.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Join.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Main

/-! # Local confluence of the products in Pardon (7.1.6) -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P} (W : FModule C P) {a b₁ b₂ : FlowFactors t}

/-- For distinct slots in increasing order, both residual steps are products.
The smaller merge shifts the larger slot one place to the left. -/
private theorem ordered_product_square
    (c₁ : Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val < (c₂.productPosition h₂).slot.val) :
    ∃ (w : FlowFactors t) (d₁ : Coarsens b₁ w) (e₁ : d₁.IsProd)
      (d₂ : Coarsens b₂ w) (e₂ : d₂.IsProd),
      W.elemStep c₁ (Or.inl h₁) ≫ W.elemStep d₁ (Or.inl e₁) =
      W.elemStep c₂ (Or.inl h₂) ≫ W.elemStep d₂ (Or.inl e₂) := by
  obtain ⟨w, d₁, e₁, d₂, e₂, left, right⟩ := c₁.prod_ordered_join h₁ c₂ h₂ ord
  refine ⟨w, d₁, e₁, d₂, e₂, ?_⟩
  rcases (Nat.succ_le_of_lt ord).eq_or_lt with adj | sep
  · exact W.elemStep_prod_adjacent c₁ h₁ c₂ h₂ adj d₁ e₁ d₂ e₂ left right
  · exact W.elemStep_prod_disjoint c₁ h₁ c₂ h₂ sep d₁ e₁ d₂ e₂ left right

/-- Two first products in (7.1.6) agree after transport or complete to a
commutative square. We compare slot indices, even for repeated breakpoints. -/
theorem elemStep_diamond_prod_prod
    (c₁ : Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : Coarsens a b₂) (h₂ : c₂.IsProd) :
    W.Diamond c₁ (Or.inl h₁) c₂ (Or.inl h₂) := by
  rcases lt_trichotomy (c₁.productPosition h₁).slot.val (c₂.productPosition h₂).slot.val
    with lt | same | gt
  · obtain ⟨w, d₁, e₁, d₂, e₂, eq⟩ := W.ordered_product_square c₁ h₁ c₂ h₂ lt
    exact Or.inr ⟨w, d₁, Or.inl e₁, d₂, Or.inl e₂, eq⟩
  · have h := c₁.prod_same_slot_target h₁ c₂ h₂ same
    exact Or.inl ⟨h, W.elemStep_congr c₁ (Or.inl h₁) c₂ (Or.inl h₂) h⟩
  · obtain ⟨w, d₂, e₂, d₁, e₁, eq⟩ := W.ordered_product_square c₂ h₂ c₁ h₁ gt
    exact Or.inr ⟨w, d₁, Or.inl e₁, d₂, Or.inl e₂, eq.symm⟩

end ImplicitAtlas.Full.FA.FModule
end
