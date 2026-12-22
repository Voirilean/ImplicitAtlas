import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.LocalEquations
import ImplicitAtlas.Specs.Full.AN.NodeResolution

noncomputable section
namespace ImplicitAtlas.Full.AN

example (d b : ℕ) (f : Set (Fin b)) (p : (Fin d → ℂ) × (Fin b → ℝ)) :
    p ∈ neckParameters d b f ↔ (∀ i, 0 ≤ p.2 i) ∧ ∀ i ∈ f, p.2 i = 0 := Iff.rfl
example {T : Type} [AddCommGroup T] (S s : ℝ) (θ t : T) :
    bubbleSeam S θ s t = (6 * S - s, θ - t) := rfl
example {T : Type} (S s : ℝ) (t : T) : mainSeam S s t = (s - 6 * S, t) := rfl
example {V : Type} [AddCommGroup V] [Module ℝ V] (χ : ℝ → ℝ) (S s : ℝ) (v : V) :
    flattenEnd χ S s v = χ (S - s) • v := rfl

end ImplicitAtlas.Full.AN
end
