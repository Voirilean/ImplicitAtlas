import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]
example (F : KComplex R X) : weakLower F ↔
    ∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ K : KSet X, K.1 ⊆ U → ∀ i : ℤ, i ≤ N → Subsingleton ↥((F.obj K).homology i) := Iff.rfl
example (F : KComplex R X) : pureK F ↔
    homK F ∧ (∀ (x : X) (i : ℤ), i ≠ 0 → Subsingleton ↥((pointValue F x).homology i)) ∧
    weakLower F := Iff.rfl

end ImplicitAtlas.Full.HA
end
