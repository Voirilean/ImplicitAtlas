import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowFactors
import ImplicitAtlas.Specs.Full.FA.CofibrantFlow

noncomputable section
namespace ImplicitAtlas.Full.FA

example {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    flowCofibration f ↔ Function.Injective f ∧ Module.Projective R (N ⧸ LinearMap.range f) := Iff.rfl
example (A B : ℤ → Type) (i : ℤ) : cylinderTerm A B i = (A i × A (i-1) × B i) := rfl

end ImplicitAtlas.Full.FA
end
