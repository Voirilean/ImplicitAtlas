import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.CircleVirtual
import ImplicitAtlas.Specs.Full.EQ.OrbitComparison

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {R U V : Type} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (pull : U →ₗ[R] V) (v : V →ₗ[R] R) (z : U) :
    orbitDualPush pull v z = v (pull z) := rfl
example {A B C D : Type} (c : A → B) (g : A → C) (p : B → D) (o : C → D) :
    orbitComparisonLaw c g p o ↔ Function.Bijective c ∧ ∀ z, p (c z) = o (g z) := Iff.rfl

end ImplicitAtlas.Full.EQ
end
