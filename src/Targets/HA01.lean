import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

noncomputable section
namespace ImplicitAtlas.Full.HA

open CategoryTheory
variable {R X : Type} [CommRing R] [TopologicalSpace X]
example (a b : ZMod 2) : exchangeSign R a b = if a = 1 ∧ b = 1 then (-1 : R) else 1 := rfl
example (F : KComplex R X) (x : X) : pointValue F x = F.obj ⟨{x}, isCompact_singleton⟩ := rfl
example {F G : KComplex R X} (u : KArrow F G) (K L : KSet X) (h : L.1 ⊆ K.1) :
    F.res K L h ≫ u.app L = u.app K ≫ G.res K L h := u.naturality K L h
example {F G : KComplex R X} (u : KArrow F G) : objectwiseIso u ↔
    ∀ (K : KSet X) (q : ℤ), Function.Bijective (HomologicalComplex.homologyMap (u.app K) q) := Iff.rfl

end ImplicitAtlas.Full.HA
end
