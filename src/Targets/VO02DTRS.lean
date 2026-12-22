import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeSections

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
    (ht : ∀ (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
      (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)),
      τ x = Impl.BoundaryExact.viaEdge A h O Obd e eb x I y p)
    (U : Opens X) (a : O.openModule.obj U) :
    IsSection Obd (Subtype.val ⁻¹' U.1 : Set ↥A.boundary)
      (fun x => τ x.val (HA.openGerm O.openModule U x.val.val x.property a)) :=
  Impl.BoundaryExact.edgeSections A h O Obd e he eb heb τ ht U a

end ImplicitAtlas.Full.GA
end
