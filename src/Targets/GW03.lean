import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.GW.StableMaps

noncomputable section
namespace ImplicitAtlas.Full.GW

variable {C X U Y : Type} {n : ℕ}
example (aut : Set (Equiv.Perm C)) (l : Fin n → C) (u : C → X) :
    mapStable aut l u ↔
      {e : Equiv.Perm C | e ∈ aut ∧ (∀ i, e (l i) = l i) ∧ ∀ z, u (e z) = u z}.Finite := Iff.rfl
example (u : C → X) (ι : C → U) (p : X × U) :
    p ∈ graph u ι ↔ ∃ z : C, (u z, ι z) = p := Iff.rfl
example [MetricSpace Y] (A B : Set Y) (ε : ℝ) : graphClose A B ε ↔
    (∀ a ∈ A, ∃ b ∈ B, dist a b < ε) ∧ (∀ b ∈ B, ∃ a ∈ A, dist b a < ε) := Iff.rfl

end ImplicitAtlas.Full.GW
end
