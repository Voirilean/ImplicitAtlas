import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars
import ImplicitAtlas.Specs.Full.DR.RelativePairing

noncomputable section
namespace ImplicitAtlas.Full.DR

open CategoryTheory
variable {R : Type} [CommRing R] {C D : Cochains R}
example (u : C ⟶ D) (d : ℤ) (x : C.X d) (y : D.X (d-1)) :
    fiberStep u d x y = (C.d d (d+1) x, u.f d x - D.d (d-1) d y) := rfl
example (u : C ⟶ D) (d : ℤ) (M : ModuleCat.{0} R)
    (a : C.X d →ₗ[R] M) (b : D.X (d-1) →ₗ[R] M) :
    closedPair u d M a b ↔ ∀ (x : C.X (d-1)) (y : D.X (d-2)),
      a (C.d (d-1) d x) + b (u.f (d-1) x - D.d (d-2) (d-1) y) = 0 := Iff.rfl

end ImplicitAtlas.Full.DR
end
