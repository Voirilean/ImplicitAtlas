import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPA (W : FModule C P) {a b₁ b₂ : FlowFactors t}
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
  FModule.elemStep_prod_adjacent W c₁ h₁ c₂ h₂ ord d₁ e₁ d₂ e₂ left right

end ImplicitAtlas.Full.FA
end
