import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeModel

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val)
    (c : NormalModel A I J ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩) :
    ∃ cb : NormalModel (boundaryAtlas A h) I J y z,
      (∀ w, w ∈ (c.edgeAt z.val.property).source ↔ edgeSwap A h J w ∈ cb.chart.source) ∧
      (∀ w ∈ (c.edgeAt z.val.property).source, cb.chart (edgeSwap A h J w) =
        (edgeSwap A h I ((c.edgeAt z.val.property) w).1, ((c.edgeAt z.val.property) w).2)) :=
  restrictEdgeModel A h I J hIJ y z r c

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
