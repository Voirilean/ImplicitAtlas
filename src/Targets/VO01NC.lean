import ImplicitAtlas.Specs.Full.GA.NormalComparison
import ImplicitAtlas.Specs.Full.GA.OrientationProducts
import ImplicitAtlas.Specs.Full.GA.OrientationEquivariance

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
example (A : Atlas X ι d) (R : Type) [CommRing R] : Prop := NormalComparisonLaws A R
example (A : Atlas X ι d) (R : Type) [CommRing R] (u : NormalComparisonLaws A R) (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z) : (ObsLine A.lab J R →ₗ[R] chartLine A J z R) ≃ₗ[R] (ObsLine A.lab I R →ₗ[R] chartLine A I y R) := NormalComparison A R u I J h y z p c
example (A : Atlas X ι d) (R : Type) [CommRing R] : Prop := NormalComparisonIndependent A R
example (A : Atlas X ι d) (R : Type) [CommRing R] : Prop := NormalComparisonEquivariant A R
example (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R) (e : OrientationIdentification A R O) : Prop := NormalCompatible A R O e

end ImplicitAtlas.Full.GA
end
