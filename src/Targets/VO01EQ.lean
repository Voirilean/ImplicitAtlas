import ImplicitAtlas.Specs.Full.GA.OrientationEquivariance
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.HA.PointTransport

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
example (A : Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I) : chartLine A I y R →ₗ[R] chartLine A I (A.regularAct I g y) R := chartTransport A R I y g
example (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R) (e : OrientationIdentification A R O) : Prop := EquivariantIdentification A R O e

end ImplicitAtlas.Full.GA
end
