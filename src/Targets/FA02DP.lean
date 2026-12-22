import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P}

theorem verify_FA02DP (W : FModule C P) {u v₁ v₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens u v₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens u v₂) (h₂ : c₂.IsProd) :
    W.Diamond c₁ (Or.inl h₁) c₂ (Or.inl h₂) :=
  W.elemStep_diamond_prod_prod c₁ h₁ c₂ h₂

end ImplicitAtlas.Full.FA
end
