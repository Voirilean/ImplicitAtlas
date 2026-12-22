import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.HF.CappedOrbits

noncomputable section
namespace ImplicitAtlas.Full.HF

example {M : Type} [TopologicalSpace M] (φ : M → M) (γ : M → LoopCircle → M) (x : M) :
    x ∈ contractibleFixed φ γ ↔
      φ x = x ∧ ∃ u : C(CappingDisk, M), ∀ z : LoopCircle,
        u ⟨z.val, le_of_eq z.property⟩ = γ x z := Iff.rfl
example {G : Type} (c₁ : G → ℤ) (area : G → ℝ) (a : G) :
    spherePeriod c₁ area a = (2 * c₁ a, area a) := rfl

end ImplicitAtlas.Full.HF
end
