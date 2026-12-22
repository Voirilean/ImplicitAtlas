import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeCycle

open CategoryTheory TopologicalSpace
noncomputable section
namespace ImplicitAtlas.Full.GA
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}

example (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) (y : (boundaryAtlas A h).Regular I) :
    y ∈ (Impl.BoundaryExact.edgeKSet A h I K).1 ↔
      (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1 :=
  Impl.BoundaryExact.mem_edgeKSet A h I K y

example (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) (y : (boundaryAtlas A h).Regular I)
    (hy : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ interior K.1) :
    y ∈ interior (Impl.BoundaryExact.edgeKSet A h I K).1 :=
  Impl.BoundaryExact.edgeKSet_interior A h I K y hy

example (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K) :
    ∃ c' : ReliefCycle (boundaryAtlas A h) I R (Impl.BoundaryExact.edgeKSet A h I K),
      ∀ (y : (boundaryAtlas A h).Regular I) (hy : y ∈ (Impl.BoundaryExact.edgeKSet A h I K).1)
        (hy' : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1)
        (v : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)),
        c.Represents ⟨y.val.val, y.property⟩ hy' v →
          c'.Represents y hy (Impl.BoundaryExact.edgeLine A h R I y v) :=
  Impl.BoundaryExact.edgeReliefCycle A h R I K c

end ImplicitAtlas.Full.GA
end
