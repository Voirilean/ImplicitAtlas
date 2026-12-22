import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Specs.Full.DR.LocalDual

noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R X : Type} [CommRing R] [TopologicalSpace X]
example (F : HA.OnCompacts R X) : finiteLocal F ↔
    ∀ x : X, ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧
      ∃ e : ∀ K : KSet X, K.1 ⊆ U →
          (F.obj K ≃ₗ[R] LocallyConstant ↥K.1 (Fin n → R)),
        ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U) (z : F.obj K) (y : ↥L.1),
          e L (h.trans g) (F.res K L h z) y = e K g z ⟨y.val, h y.property⟩ := Iff.rfl
example {A B M : ModuleCat.{0} R} (t : A ≃ₗ[R] B) (v : A →ₗ[R] M) (y : B) :
    dualTransport t v y = v (t.symm y) := rfl

end ImplicitAtlas.Full.DR
end
