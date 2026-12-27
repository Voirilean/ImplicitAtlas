import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowCofibration

/-!
# Contractions of a supercomplex onto a copy of the coefficient ring

`Retr C` records a homotopy retraction of `C` onto `R` placed in degree zero: a degree zero
cycle `e`, a functional `f` on degree zero cochains vanishing on boundaries with `f e = 1`, and a
contracting homotopy of `id - e ∘ f`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open CategoryTheory

variable {R : Type} [CommRing R]

/-- A contraction of `C` onto `R` in degree zero. -/
structure Retr (C : SuperComplex R) where
  e : C.X 0
  f : C.X 0 →ₗ[R] R
  h : ∀ j i : ℤ, C.X j →ₗ[R] C.X i
  de : (C.d 0 1).hom e = 0
  fd : ∀ y : C.X (-1), f ((C.d (-1) 0).hom y) = 0
  fe : f e = 1
  htpy0 : ∀ x : C.X 0, x = f x • e + (C.d (-1) 0).hom (h 0 (-1) x) + h 1 0 ((C.d 0 1).hom x)
  htpy : ∀ i j k : ℤ, j ≠ 0 → i + 1 = j → j + 1 = k → ∀ x : C.X j,
    x = (C.d i j).hom (h j i x) + h k j ((C.d j k).hom x)

namespace Retr

variable {C : SuperComplex R}

/-- A degree zero cycle is its coefficient times `e` up to a boundary. -/
theorem cycle0 (ρ : Retr C) (x : C.X 0) (hx : (C.d 0 1).hom x = 0) :
    x = ρ.f x • ρ.e + (C.d (-1) 0).hom (ρ.h 0 (-1) x) := by
  have := ρ.htpy0 x
  rwa [hx, map_zero, add_zero] at this

/-- The coefficient of a cycle cohomologous to `e` is one. -/
theorem f_of_sub (ρ : Retr C) (x : C.X 0) (y : C.X (-1))
    (h : x - ρ.e = (C.d (-1) 0).hom y) : ρ.f x = 1 := by
  have : x = ρ.e + (C.d (-1) 0).hom y := by rw [← h]; abel
  rw [this, map_add, ρ.fe, ρ.fd, add_zero]

end Retr

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end
