import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.FloerAtlas
import ImplicitAtlas.Specs.Full.EQ.FlowLocalization
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.HF.MorseLocalization

noncomputable section
namespace ImplicitAtlas.Full.HF

example {T : Type} (rot : LoopCircle → T → T) (x : T) :
    x ∈ rotatingBranch rot ↔ ¬ ∀ z, rot z x = x := Iff.rfl
example {M P : Type} (D : Set (M × LoopCircle × P)) :
    invariantDivisor D ↔ ∀ (m : M) (p : P) (z w : LoopCircle),
      (m,z,p) ∈ D ↔ (m,w,p) ∈ D := Iff.rfl
example {M : Type} (H₀ : M → ℝ) (ε : ℝ) (x : M) : smallMorse H₀ ε x = ε * H₀ x := rfl

end ImplicitAtlas.Full.HF
end
