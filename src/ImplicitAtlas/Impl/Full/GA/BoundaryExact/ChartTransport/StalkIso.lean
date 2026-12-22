import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeSections
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport.EdgeIndependent

/-!
# Pardon Def. 4.1.3 · the boundary stalk isomorphism `τ` and its section property

For every boundary point `x`, the linear isomorphism `τ x : O.fiber x ≃ₗ Obd.fiber x` is the edge
transport `viaEdge` (A.6.3) through a boundary chart over `x`; by `edgeIndependent` it does not
depend on the chart, and by `edgeSections` the restriction to the boundary of a section of `O`
over an open set is, through `τ`, a local section of `Obd`.
-/

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- **Pardon Def. 4.1.3**: the boundary stalk isomorphisms `τ x` exist; on every boundary chart
`τ x = viaEdge`, and the restriction to the boundary of an open section of `O` is, through `τ`, a
local section of `Obd`.  Only the chosen chart covers each boundary point; no global trivialization
and no continuity of `τ` beyond the section clause is used. -/
theorem stalkIso {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    ∃ (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x),
      (∀ (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
        (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)),
        τ x = viaEdge A h O Obd e eb x I y p) ∧
      (∀ (U : Opens X) (a : O.openModule.obj U),
        IsSection Obd (Subtype.val ⁻¹' U.1 : Set ↥A.boundary)
          (fun x => τ x.val (HA.openGerm O.openModule U x.val.val x.property a))) := by
  choose I y hy p using fun x : ↥A.boundary => (boundaryAtlas A h).covering x
  let τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x := fun x =>
    viaEdge A h O Obd e eb x (I x) ⟨y x, hy x⟩ (p x)
  have ht : ∀ (x : ↥A.boundary) (J : Finset ι) (z : (boundaryAtlas A h).Regular J)
      (q : Foot (boundaryAtlas A h).transitions ∅ J z.val ((boundaryAtlas A h).base x)),
      τ x = viaEdge A h O Obd e eb x J z q := fun x J z q =>
    edgeIndependent A h O Obd e he eb heb x (I x) J ⟨y x, hy x⟩ z (p x) q
  exact ⟨τ, ht, fun U a => edgeSections A h O Obd e he eb heb τ ht U a⟩

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
