import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NewtonPicard
import ImplicitAtlas.Specs.Full.AN.GluingGerm

noncomputable section
namespace ImplicitAtlas.Full.AN

example {P M Z : Type} [TopologicalSpace P] [TopologicalSpace M]
    (g : P → M) (p : P) (x : M) (reg : Set M) (a : P → Z) (b : M → Z) :
    projectedChart g p x reg a b ↔
      g p = x ∧ ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsOpen (g '' U) ∧ g '' U ⊆ reg ∧
        (∀ t ∈ U, b (g t) = a t) ∧
        ∃ e : ↥U ≃ₜ ↥(g '' U), ∀ t : ↥U, (e t).val = g t.val := Iff.rfl
example (μ gap s N l r : ℝ) : cylinderBound μ gap s N l r =
    Real.exp (-μ * gap * s) * l + Real.exp (-μ * gap * (N - s)) * r := rfl

end ImplicitAtlas.Full.AN
end
