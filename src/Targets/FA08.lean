import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve
import ImplicitAtlas.Specs.Full.FA.FlowDescent

noncomputable section
namespace ImplicitAtlas.Full.FA

example {P R : Type} [One R] (X : ℕ → P → P → Type)
    (reg : ∀ p, Set (X 1 p p)) (orient : ∀ p, X 1 p p → R) :
    degenerateFlowConditions X reg orient ↔
    (∀ p, Nonempty (X 1 p p) ∧ Subsingleton (X 1 p p) ∧
      reg p = Set.univ ∧ ∀ x, orient p x = 1) ∧
    ∀ p q, p ≠ q → IsEmpty (X 0 p q) → ∀ i, IsEmpty (X i p q) := Iff.rfl
example {R X : Type} [AddCommGroup R] [Fintype X]
    (n : ℕ) (gp gq : ℤ) (weight : X → R) :
    regularFlowCount n gp gq weight =
      if gq - gp = 1 - (n : ℤ) then ∑ x, weight x else 0 := rfl

end ImplicitAtlas.Full.FA
end
