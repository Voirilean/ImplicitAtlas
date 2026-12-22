import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels

noncomputable section
namespace ImplicitAtlas.Full.DR

open CategoryTheory
variable {R : Type} [CommRing R]
example {P D : Cochains R} (f : P ⟶ D) : nullChain f ↔
    ∃ h : ∀ i j : ℤ, P.X i →ₗ[R] D.X j, ∀ (i : ℤ) (x : P.X i),
      f.f i x = D.d (i-1) i (h i (i-1) x) + h (i+1) i (P.d i (i+1) x) := Iff.rfl
example (P : Cochains R) : isKProjective P ↔
    ∀ D : Cochains R, (∀ i : ℤ, Subsingleton ↥(D.homology i)) →
      ∀ f : P ⟶ D, nullChain f := Iff.rfl
example {C : Cochains R} (P : Model C) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap P.toComplex i) := P.quasi i

end ImplicitAtlas.Full.DR
end
