import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.LineIso

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
    (ht : ∀ (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
      (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)),
      τ x = Impl.BoundaryExact.viaEdge A h O Obd e eb x I y p) :
    ∃ (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
        chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
      ∀ (x : ↥A.boundary) (I : Finset ι) (y' : (boundaryAtlas A h).Regular I)
          (hf : Foot A.transitions ∅ I y'.val.val (A.base x.val))
          (hfb : Foot (boundaryAtlas A h).transitions ∅ I y'.val ((boundaryAtlas A h).base x))
          (L : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y'.val.val, y'.property⟩ R),
        eb I x y' hfb (τ x ((e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)) =
          (β I y').toLinearMap ∘ₗ L :=
  Impl.BoundaryExact.lineIso A h O Obd e eb τ ht

end ImplicitAtlas.Full.GA
end
