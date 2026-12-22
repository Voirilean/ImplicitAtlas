import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.TransportChains
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (F : NerveTransport R P) : CochainComplex (ModuleCat.{0} R) ℤ := transportComplex R F
example {F : NerveTransport R P} {G : NerveTransport R Q} {a : NerveArrow P Q} (u : TransportMap a F G) : transportComplex R F ⟶ transportComplex R G := transportChainMap R u
example (F : NerveTransport R P) (n : ℤ) (h : 0 < n) : Subsingleton ((transportComplex R F).X n) := transportComplex_positive R F n h
end ImplicitAtlas.Full.SA
end
