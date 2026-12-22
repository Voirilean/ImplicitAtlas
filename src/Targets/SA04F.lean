import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Impl.Full.SA.NerveMapComposition
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (P : Pieces X) (p : ℕ) : nerveMap R (NerveArrow.identity P) p = LinearMap.id := nerveMap_id R P p
example (a : NerveArrow P Q) (b : NerveArrow Q U) (p : ℕ) : nerveMap R (a.comp b) p = (nerveMap R b p).comp (nerveMap R a p) := nerveMap_comp R a b p
example (a b : NerveArrow P Q) (h : a.Agree b) (p : ℕ) : nerveMap R a p = nerveMap R b p := nerveMap_congr R a b h p
end ImplicitAtlas.Full.SA
end
