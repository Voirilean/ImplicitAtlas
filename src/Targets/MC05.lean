import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian

noncomputable section
namespace ImplicitAtlas.Full.MC

example {M : Type} (crit : Set M) (flow : ℝ → ℝ → M → M) :
    onlyCriticalPeriods crit flow ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ p : M,
      (flow ε 1 p = p ↔ p ∈ crit) ∧ (p ∈ crit → ∀ t : ℝ, flow ε t p = p) := Iff.rfl
example {M : Type} (u : ℝ → ℝ → M) :
    rotationConstant u ↔ ∀ t s : ℝ, u t s = u 0 s := Iff.rfl

end ImplicitAtlas.Full.MC
end
