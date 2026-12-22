import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.RigidifiedNeighborhood

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {R M Y : Type}
example (forget : R → M) (image : R → Set Y) (ball : Set (Set Y)) (m : M) :
    m ∈ markedNeighborhood forget image ball ↔ ∃ z : R, image z ∈ ball ∧ forget z = m := Iff.rfl
example (N P : Set (Set M)) : mutuallyCofinal N P ↔
    (∀ U ∈ N, ∃ V ∈ P, V ⊆ U) ∧ (∀ V ∈ P, ∃ U ∈ N, U ⊆ V) := Iff.rfl

end ImplicitAtlas.Full.DM
end
