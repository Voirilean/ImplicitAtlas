import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgePointCross

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {U U' N : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace N]
    (e : U ≃ₜ U') (y : U) (z : N) (m n : ℕ)
    (a : HA.pointH R y m) (b : HA.pointH R z n) :
    HA.pointHomeomorph R (e.prodCongr (Homeomorph.refl N)) (y,z) (m+n)
      (HA.pointCross R l y z m n (a ⊗ₜ[R] b)) =
    HA.pointCross R l (e y) z m n (HA.pointHomeomorph R e y m a ⊗ₜ[R] b) :=
  crossLeftHomeomorph R l e y z m n a b

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
