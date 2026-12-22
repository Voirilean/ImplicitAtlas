import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum

noncomputable section
namespace ImplicitAtlas.Full.GW

variable {C X : Type}
example (u : C → X) (D bd : Set X) (special : Set C)
    {T Q : C → Type} (normal : ∀ z : C, u z ∈ D → T z → Q z) (r : ℕ) :
    incidence u D bd special normal r ↔
    u ⁻¹' bd = ∅ ∧ (∀ z : C, ∀ h : u z ∈ D, z ∉ special ∧ Function.Surjective (normal z h)) ∧
    Nonempty (↥(u ⁻¹' D) ≃ Fin r) := Iff.rfl
example (g n r : ℕ) : markedRange g n r ↔ 2 * g + n + r > 2 := Iff.rfl

end ImplicitAtlas.Full.GW
end
