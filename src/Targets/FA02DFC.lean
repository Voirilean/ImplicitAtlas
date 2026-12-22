import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceCoordinates.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceComponents.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DFC (W : FModule C P) {x y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace)
    {w : FlowFactors t}
    (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
    (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace)
    (hne : (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap)
    (i : Fin w.m) :
    W.faceComponent (c₁.facePosition h₁) (i.cast e₁.1) ≫
      W.faceComponent (d₁.facePosition e₁) i =
    W.faceComponent (c₂.facePosition h₂) (i.cast e₂.1) ≫
      W.faceComponent (d₂.facePosition e₂) i :=
  W.faceComponent_square c₁ h₁ c₂ h₂ d₁ e₁ d₂ e₂ hne i

end ImplicitAtlas.Full.FA
end
