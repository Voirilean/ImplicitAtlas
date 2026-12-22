import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Specs.Full.SA.PartitionCoefficients
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
#check AdaptedPartition
example {R : Type} [CommRing R] (A : AdaptedPartition R X) : Pieces X := A.base
example {R : Type} [CommRing R] (A : AdaptedPartition R X) (P : {P : Pieces X // A.base ≤ P}) : NerveTransport R P.val := A.transport P
example {R : Type} [CommRing R] (A : AdaptedPartition R X) {V W : {P : Pieces X // A.base ≤ P}} (h : V ≤ W) : TransportMap (NerveArrow.refine (show V.val ≤ W.val from h)) (A.transport W) (A.transport V) := A.step h
example (X : Type) [TopologicalSpace X] (M : ModuleCat.{0} R) : AdaptedPartition R X := constantAdaptation R X M
end ImplicitAtlas.Full.SA
end
