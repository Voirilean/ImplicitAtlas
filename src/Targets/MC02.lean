import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines

noncomputable section
namespace ImplicitAtlas.Full.MC

open Filter Topology
example {M : Type} [TopologicalSpace M] (u : ℝ → M) (p q : M) :
    lineEnds u p q ↔ Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q) := Iff.rfl
example {P M : Type} (l l' : ℝ → P) (u u' : ℝ → M) :
    simultaneousShift l l' u u' ↔ ∃ a : ℝ, ∀ t : ℝ,
      l t = l' (t + a) ∧ u t = u' (t + a) := Iff.rfl

end ImplicitAtlas.Full.MC
end
