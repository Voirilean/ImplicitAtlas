import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex

noncomputable section
namespace ImplicitAtlas.Full.HF

example {n : ℕ} (x : Fin n → ℝ) :
    x ∈ orderedParameter n ↔ Monotone x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl
example {n : ℕ} (x : Fin n → ℝ) :
    simplexPotential x = ∑ i : Fin n, Real.cos (Real.pi * x i) := rfl
example {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    simplexVelocity x i = Real.pi * Real.sin (Real.pi * x i) := rfl

end ImplicitAtlas.Full.HF
end
