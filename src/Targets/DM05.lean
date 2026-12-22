import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.RigidifiedNeighborhood
import ImplicitAtlas.Specs.Full.DM.GromovBasis

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {M : Type}
example [TopologicalSpace M] (N : M → Set (Set M)) : presentsBasis N ↔
    ∀ (x : M) (U : Set M), x ∈ interior U ↔ ∃ V ∈ N x, V ⊆ U := Iff.rfl
example (N P : M → Set (Set M)) (h : ∀ x, mutuallyCofinal (N x) (P x)) (U : Set M) :
    (∀ x ∈ U, ∃ V ∈ N x, V ⊆ U) ↔ (∀ x ∈ U, ∃ V ∈ P x, V ⊆ U) :=
  basisOpen_iff N P h U

end ImplicitAtlas.Full.DM
end
