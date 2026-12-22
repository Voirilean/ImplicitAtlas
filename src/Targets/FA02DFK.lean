import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceCoordinates.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DFK {x y₁ y₂ : FlowFactors t}
    (c₁ : Coarsens x y₁) (h₁ : c₁.IsFace)
    (c₂ : Coarsens x y₂) (h₂ : c₂.IsFace)
    {w : FlowFactors t}
    (d₁ : Coarsens y₁ w) (e₁ : d₁.IsFace)
    (d₂ : Coarsens y₂ w) (e₂ : d₂.IsFace)
    (hne : (d₁.facePosition e₁).gap ≠ (d₂.facePosition e₂).gap) :
    let p := c₁.facePosition h₁
    let q := c₂.facePosition h₂
    let a := d₁.facePosition e₁
    let b := d₂.facePosition e₂
    a.slot.val = q.slot.val ∧ b.slot.val = p.slot.val ∧
    ((p.slot.val ≠ q.slot.val ∧ a.datum.k.val = q.datum.k.val ∧
       b.datum.k.val = p.datum.k.val) ∨
     (p.slot.val = q.slot.val ∧
       ((a.datum.k.val < b.datum.k.val ∧ p.datum.k.val = b.datum.k.val - 1 ∧
         q.datum.k.val = a.datum.k.val) ∨
        (b.datum.k.val < a.datum.k.val ∧ q.datum.k.val = a.datum.k.val - 1 ∧
         p.datum.k.val = b.datum.k.val)))) :=
  c₁.face_square_indices h₁ c₂ h₂ d₁ e₁ d₂ e₂ hne

end ImplicitAtlas.Full.FA
end
