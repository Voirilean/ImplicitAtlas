import Mathlib
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies
import ImplicitAtlas.Specs.Full.HF.BrokenTrajectories

noncomputable section
namespace ImplicitAtlas.Full.HF

example (t : ℝ) : wave t = (2 / Real.pi) * Real.arctan (Real.exp (Real.pi * t)) := rfl

example (n : ℕ) (b : Fin (n - 1) → ℝ) : b ∈ cube n ↔ ∀ i, b i ∈ Set.Icc 0 1 := Iff.rfl

example {n k : ℕ} (line : Fin k → ℝ → AN.FloerSimplex n) (c : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    translateLine line c i t = line i (t + c i) := rfl

end ImplicitAtlas.Full.HF
end