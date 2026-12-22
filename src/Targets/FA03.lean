import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Specs.Full.FA.FlowAtlas

noncomputable section
namespace ImplicitAtlas.Full.FA

example {P Q : Type} (a : P → ℝ) (b : Q → ℝ) (X : P → Q → Type) :
    flowFiniteness a b X ↔
      (∀ (p : P) (M : ℝ), {q | Nonempty (X p q) ∧ b q < a p + M}.Finite) ∧
      (∃ L : ℝ, ∀ p q, Nonempty (X p q) → L ≤ b q - a p) := Iff.rfl
example (k : ℕ) (g : ℤ) : flowSign k g = if ((k : ℤ) + g) % 2 = 0 then 1 else -1 := rfl
example {A : Type} [AddCommGroup A] (k : ℕ) (g : ℤ) (x y : A) :
    productOrientation k g x y ↔ x = flowSign k g • y := Iff.rfl
example {A : Type} [AddCommGroup A] (k : ℕ) (g : ℤ) (x y : A) :
    faceOrientation k g x y ↔ -x = flowSign k g • y := Iff.rfl

end ImplicitAtlas.Full.FA
end
