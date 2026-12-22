import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleStep

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P}

example (m : ℕ) (X : Fin (m + 1) → C) :
    tensorFam m.succ X = tensorFam m (fun i => X i.castSucc) ⊗ X (Fin.last m) := rfl

example (X : Fin 0 → C) : tensorFam 0 X = 𝟙_ C := rfl

example (W : FModule C P) (u : FlowFactors t) :
    W.tensorFactors u = tensorFam u.m (fun i => W.obj (u.factor i)) := rfl

example (W : FModule C P) {u u' : FlowFactors t} (c : FlowFactors.Coarsens u u')
    (hc : c.IsProd ∨ c.IsFace) : W.tensorFactors u ⟶ W.tensorFactors u' := W.elemStep c hc

example (W : FModule C P) {u v₁ v₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens u v₁) (h₁ : c₁.IsProd ∨ c₁.IsFace)
    (c₂ : FlowFactors.Coarsens u v₂) (h₂ : c₂.IsProd ∨ c₂.IsFace) (h : v₁ = v₂) :
    W.elemStep c₁ h₁ ≫ eqToHom (congrArg W.tensorFactors h) = W.elemStep c₂ h₂ :=
  W.elemStep_congr c₁ h₁ c₂ h₂ h

example (W : FModule C P) {u v₁ v₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens u v₁) (h₁ : c₁.IsProd ∨ c₁.IsFace)
    (c₂ : FlowFactors.Coarsens u v₂) (h₂ : c₂.IsProd ∨ c₂.IsFace) :
    W.Diamond c₁ h₁ c₂ h₂ ↔
      ((∃ h : v₁ = v₂,
          W.elemStep c₁ h₁ ≫ eqToHom (congrArg W.tensorFactors h) = W.elemStep c₂ h₂) ∨
        ∃ (w : FlowFactors t) (d₁ : FlowFactors.Coarsens v₁ w) (e₁ : d₁.IsProd ∨ d₁.IsFace)
          (d₂ : FlowFactors.Coarsens v₂ w) (e₂ : d₂.IsProd ∨ d₂.IsFace),
          W.elemStep c₁ h₁ ≫ W.elemStep d₁ e₁ = W.elemStep c₂ h₂ ≫ W.elemStep d₂ e₂) :=
  Iff.rfl

end ImplicitAtlas.Full.FA
end
