import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct
import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.HA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

example (R : Type) [CommRing R] (h : RelativeShuffleLeibniz R) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y) (p q : ℕ) : (pointH R x p ⊗[R] pointH R y q) →ₗ[R] pointH R (x,y) (p+q) := pointCross R h x y p q
example (R : Type) [CommRing R] : Prop := PointCrossLocalIso R

end ImplicitAtlas.Full.HA
end
