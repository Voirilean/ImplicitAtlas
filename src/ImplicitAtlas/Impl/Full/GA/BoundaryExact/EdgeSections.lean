import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeRegular

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
theorem edgeSections {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x)
    (ht : ∀ (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
      (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)),
      τ x = viaEdge A h O Obd e eb x I y p)
    (U : Opens X) (a : O.openModule.obj U) :
    IsSection Obd (Subtype.val ⁻¹' U.1 : Set ↥A.boundary)
      (fun x => τ x.val (HA.openGerm O.openModule U x.val.val x.property a)) := by
  -- Pardon Def. 4.1.3: represent the ambient section on the regular zero graph.
  intro x
  obtain ⟨I, y, hy, py⟩ := (boundaryAtlas A h).covering x.val
  let S : Set (RegularZero A I) := {z | z.base ∈ U}
  let T : Set (RegularZero (boundaryAtlas A h) I) := {z | z.base.val ∈ U}
  have hS : IsOpen S := U.isOpen.preimage (RegularZero.pr₁ A I).continuous
  have hT : IsOpen T := U.isOpen.preimage
    (continuous_subtype_val.comp (RegularZero.pr₁ (boundaryAtlas A h) I).continuous)
  let t := fun z : S => e I z.val.base z.val.chart z.val.foot
    (HA.openGerm O.openModule U z.val.base z.property a)
  have hreg : IsRegularSection A I R S t :=
    (he.1 I S hS).1 _ (isPulledBackSection_germ O (fun z : RegularZero A I => z.base) U a)
  -- (A.6.3), (A.6.7): transfer the boundary component of one local cycle.
  have hbd := edgeRegularSection A h R I S T (fun _ hz => hz) t hreg
  have hloc := (heb.1 I T hT).2 _ hbd
  let z₀ : T := ⟨⟨x.val, ⟨y, hy⟩, py⟩, x.property⟩
  obtain ⟨V, hx, b, hb⟩ := hloc z₀
  -- Restrict to the open footprint so that every point admits a lift to this chart.
  let W : Opens ↥A.boundary :=
    ⟨(boundaryAtlas A h).regularImage I, (boundaryAtlas A h).regularImage_open I⟩
  refine ⟨V ⊓ W, ⟨hx, y, hy, py⟩, Obd.openModule.res V (V ⊓ W) inf_le_left b, ?_⟩
  intro x' hx'
  obtain ⟨y', hy', py'⟩ := hx'.2
  let z' : T := ⟨⟨x'.val, ⟨y', hy'⟩, py'⟩, x'.property⟩
  dsimp only
  rw [ht x'.val I ⟨y', hy'⟩ py']
  exact (hb z' hx'.1).trans
    (HA.openGerm_res Obd.openModule (show V ⊓ W ≤ V from inf_le_left) x'.val hx' b).symm

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
