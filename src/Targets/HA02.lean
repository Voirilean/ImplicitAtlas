import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients
import ImplicitAtlas.Specs.Full.HA.SheafOperations

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (f : C(X,Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : KComplex R X)
    (L : KSet Y) : (directK f hf F).obj L = F.obj ⟨f ⁻¹' L.1, hf L⟩ := rfl
example (f : C(X,Y)) (hf : Function.Injective f) (F : KComplex R Y)
    (K : KSet X) : (inverseK f hf F).obj K = F.obj ⟨f '' K.1, K.2.image f.continuous⟩ := rfl

end ImplicitAtlas.Full.HA
end
