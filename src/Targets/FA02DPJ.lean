import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Join.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPJ {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val < (c₂.productPosition h₂).slot.val) :
    ∃ (w : FlowFactors t) (d₁ : FlowFactors.Coarsens b₁ w) (e₁ : d₁.IsProd)
      (d₂ : FlowFactors.Coarsens b₂ w) (e₂ : d₂.IsProd),
      (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val ∧
      (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val :=
  FlowFactors.Coarsens.prod_ordered_join c₁ h₁ c₂ h₂ ord

end ImplicitAtlas.Full.FA
end
