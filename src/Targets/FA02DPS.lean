import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.SameSlot.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPS {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (same : (c₁.productPosition h₁).slot.val = (c₂.productPosition h₂).slot.val) :
    b₁ = b₂ :=
  FlowFactors.Coarsens.prod_same_slot_target c₁ h₁ c₂ h₂ same

end ImplicitAtlas.Full.FA
end
