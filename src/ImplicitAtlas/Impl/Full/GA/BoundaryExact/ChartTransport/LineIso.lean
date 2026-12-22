import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- Pardon, Def. 4.1.3 and Remark 4.4.1. In the chart identifications,
boundary transport postcomposes with the comparison of the chart lines. -/
theorem lineIso {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
    (ht : ∀ (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
      (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)),
      τ x = viaEdge A h O Obd e eb x I y p) :
    ∃ (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
        chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
      ∀ (x : ↥A.boundary) (I : Finset ι) (y' : (boundaryAtlas A h).Regular I)
          (hf : Foot A.transitions ∅ I y'.val.val (A.base x.val))
          (hfb : Foot (boundaryAtlas A h).transitions ∅ I y'.val ((boundaryAtlas A h).base x))
          (L : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y'.val.val, y'.property⟩ R),
        eb I x y' hfb (τ x ((e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)) =
          (β I y').toLinearMap ∘ₗ L := by
  refine ⟨fun I y => edgeLine A h R I y, ?_⟩
  intro x I y hf hfb L
  rw [ht x I y hfb]
  unfold viaEdge
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (e I x.val ⟨y.val.val, y.property⟩ hf).apply_symm_apply]
  exact (eb I x y hfb).apply_symm_apply
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y) L)

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
