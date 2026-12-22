import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.PartitionNerve

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X : Type}
example (P Q : Pieces X) : P ≤ Q ↔ ∀ F ∈ Q.parts, ∃ E ∈ P.parts, F ⊆ E := Iff.rfl
example [TopologicalSpace X] (P : Pieces X) (p : ℕ) :
    nerveFaces P p =
      {T : Finset ↥P.parts // T.card = p+1 ∧ ∃ x : X, ∀ E ∈ T, x ∈ closure E.val} := rfl

end ImplicitAtlas.Full.SA
end
