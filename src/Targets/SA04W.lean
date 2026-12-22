import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.PartitionCoefficients
import ImplicitAtlas.Specs.Full.SA.TransportChains
import ImplicitAtlas.Specs.Full.SA.ConstantNerveSystem
import ImplicitAtlas.Specs.Full.SA.LocalNerveSystem
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (A : AdaptedPartition R X) : InverseComplex R {P : Pieces X // A.base ≤ P} := localNerveSystem R A
example (A : AdaptedPartition R X) : CochainComplex (ModuleCat.{0} R) ℤ := localSteenrod R A
example (A : AdaptedPartition R X) (d : ℤ) : ModuleCat.{0} R := localSteenrodH R A d
example (A : AdaptedPartition R X) (d : ℤ) : localSteenrodH R A d = (derivedLimit (localNerveSystem R A)).homology (-d) := rfl
end ImplicitAtlas.Full.SA
end
