import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExcision

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example (R : Type) [CommRing R] (u : HA.PointExcision R)
    {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace U'] [TopologicalSpace V'] [T2Space U] [T2Space V]
    [T2Space U'] [T2Space V'] (a : U ≃ₜ U') (b : V ≃ₜ V')
    (f : PartialHomeomorph U V) (g : PartialHomeomorph U' V')
    (hs : ∀ w, w ∈ f.source ↔ a w ∈ g.source)
    (ht : ∀ w ∈ f.source, g (a w) = b (f w))
    (w : U) (hw : w ∈ f.source) (n : ℕ) (x : HA.pointH R w n) :
    cast (congrArg (fun v : V' => ↥(HA.pointH R v n)) (ht w hw))
      (HA.pointTransport R u g (a w) ((hs w).mp hw) n (HA.pointHomeomorph R a w n x)) =
    HA.pointHomeomorph R b (f w) n (HA.pointTransport R u f w hw n x) :=
  transportSquare R u a b f g hs ht w hw n x

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
