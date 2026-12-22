import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
-- DR02 must expose the genuine Hom complex (d φ = d_D φ - (-1)^q φ d_P)
-- through both Basic and Specs.Full.DR.DerivedHom (for DR05).
-- Define it in one and re-export it in the other, without circular imports.
import ImplicitAtlas.Impl.Full.DR.DerivedHom.Basic

noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R : Type} [CommRing R]
example {C : Cochains R} (P : Model C) (D : Cochains R) (q : ℤ) :
    (derivedHomComplex P.source D).X q = ModuleCat.of R (∀ i : ℤ, P.source.X i →ₗ[R] D.X (i+q)) :=
  derivedHom_term P D q
example (P : Cochains R) (M : ModuleCat.{0} R) (d : ℤ) (u : P.X d →ₗ[R] M) :
    dualBoundary P M d u ↔
      ∃ v : P.X (d+1) →ₗ[R] M, ∀ x : P.X d, u x = v (P.d d (d+1) x) := Iff.rfl

end ImplicitAtlas.Full.DR
end
