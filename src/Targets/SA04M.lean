import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Impl.Full.SA.NerveBoundaryMap
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (a : NerveArrow P Q) (p : ℕ) (x : NerveGroup R P (p+1)) : nerveBoundary R Q p (nerveMap R a (p+1) x) = nerveMap R a p (nerveBoundary R P p x) := nerveMap_boundary R a p x
end ImplicitAtlas.Full.SA
end
