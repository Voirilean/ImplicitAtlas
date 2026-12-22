import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.MarkedNodes

noncomputable section
namespace ImplicitAtlas.Full.GW

variable {N C X : Type} {n : ℕ}
example (ν : N → C) (l : Fin n → C) :
    legalMarks ν l ↔ Function.Injective l ∧
      ∀ i : Fin n, ¬ ∃ a b : N, a ≠ b ∧ ν a = l i ∧ ν b = l i := Iff.rfl
example (ν : N → C) (hs : Function.Surjective ν) (f : N → X) :
    (∀ a b : N, ν a = ν b → f a = f b) ↔ ∃ u : C → X, f = u ∘ ν :=
  branchMatching_iff ν hs f

end ImplicitAtlas.Full.GW
end
