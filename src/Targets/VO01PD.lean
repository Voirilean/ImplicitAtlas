import ImplicitAtlas.Specs.Full.GA.OrientationProducts
import ImplicitAtlas.Specs.Full.GA.NormalModel
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
example (A : Atlas X ι d) (R : Type) [CommRing R] : Prop := NormalProductLaws A R
example (A : Atlas X ι d) (R : Type) [CommRing R] (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J) : ObsLine A.lab J R ≃ₗ[R] (ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R) := obsDecomposition A R u I J h
example (A : Atlas X ι d) (R : Type) [CommRing R] (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z) : chartLine A J z R ≃ₗ[R] (chartLine A I y R ⊗[R] ObsLine A.lab (J \ I) R) := chartDecomposition A R u I J h y z p c

end ImplicitAtlas.Full.GA
end
