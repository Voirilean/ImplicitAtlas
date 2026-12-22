import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceJoin.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DFJ {x y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace) :
    y₁ = y₂ ∨ ∃ (w : FlowFactors t) (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
      (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace),
      (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap :=
  c₁.face_join h₁ c₂ h₂

end ImplicitAtlas.Full.FA
end
