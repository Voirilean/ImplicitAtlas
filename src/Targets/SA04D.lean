import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.NerveComplex
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (P : Pieces X) (p : ℕ) (x : NerveGroup R P (p+2)) : nerveBoundary R P p (nerveBoundary R P (p+1) x) = 0 := nerveBoundary_sq R P p x
example (P : Pieces X) : CochainComplex (ModuleCat.{0} R) ℤ := nerveComplex R P
example (P : Pieces X) (p : ℕ) : (nerveComplex R P).X (-(p : ℤ)) ≃ₗ[R] NerveGroup R P p := nerveCoordinates R P p
example (P : Pieces X) (n : ℤ) (h : 0 < n) : Subsingleton ((nerveComplex R P).X n) := nerveComplex_positive R P n h
example (P : Pieces X) (p : ℕ) (x : (nerveComplex R P).X (-((p+1 : ℕ) : ℤ))) : nerveCoordinates R P p ((nerveComplex R P).d (-((p+1 : ℕ) : ℤ)) (-(p : ℤ)) x) = nerveBoundary R P p (nerveCoordinates R P (p+1) x) := nerveCoordinates_d R P p x
end ImplicitAtlas.Full.SA
end
