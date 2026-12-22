import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeNormal
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.EdgeIndependent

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
    (x : ↥A.boundary) (I J : Finset ι)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (q : Foot (boundaryAtlas A h).transitions ∅ J z.val ((boundaryAtlas A h).base x)) :
    Impl.BoundaryExact.viaEdge A h O Obd e eb x I y p =
      Impl.BoundaryExact.viaEdge A h O Obd e eb x J z q :=
  Impl.BoundaryExact.edgeIndependent A h O Obd e he eb heb x I J y z p q

end ImplicitAtlas.Full.GA
end
