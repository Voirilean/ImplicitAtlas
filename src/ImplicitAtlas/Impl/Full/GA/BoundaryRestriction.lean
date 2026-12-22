import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.CompactSections
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.BoundaryArrow

/-!
# The boundary restriction sequence (Pardon (4.4.2), Remark 4.4.1)

Assemble `RelativeBoundaryExact` from the two halves proved upstream:

* `Impl.BoundaryExact.compactSections` produces `φ : o_{X rel ∂} → o_X` with the open and compact
  descriptions of its sections and with bijective stalk map at every interior point;
* `Impl.BoundaryExact.boundaryArrow` produces `ψ : o_X → i_* o_{∂X}`, the stalk identification `σ`
  and the comparison `β`, satisfying `BoundaryStalkId`, `BoundaryRestrictionEven` (Remark 4.4.1)
  and with bijective stalk map at every boundary point.

The only new ingredient is the stalk exactness of (4.4.2) at an arbitrary point `x ∈ X`: at a
boundary point the stalk of `o_{X rel ∂}` is trivial (`relativeOpen_stalk_boundary`), so `φ_x` is
injective, `ker ψ_x = range φ_x = 0` by injectivity of `ψ_x`, and `ψ_x` is surjective; at an
interior point the stalk of `i_* o_{∂X}` is trivial (`boundaryDirect_stalk_interior`), so `φ_x` is
injective and surjective, `ker ψ_x = 0` is the range of `φ_x`, and `ψ_x` is trivially surjective.
-/

noncomputable section

namespace ImplicitAtlas.Full.GA.Impl.BoundaryRestriction

open CategoryTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- Pardon §4.4: (4.4.2) is exact on stalks, the sections of `o_{X rel ∂}` are the relative
sections of `o_X` (on opens and on compact sets), the stalk of `i_* o_{∂X}` at a boundary point is
identified through `σ` with the stalk of `o_{∂X}`, and the last map is the even boundary
restriction of Remark 4.4.1. -/
theorem relativeBoundaryExact (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (e : OrientationIdentification A R O) (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    RelativeBoundaryExact A h O Obd e he eb heb := by
  obtain ⟨φ, hφ, hinterior, hK⟩ := ImplicitAtlas.Full.GA.Impl.BoundaryExact.compactSections A O
  obtain ⟨ψ, σ, β, hσ, heven, hboundary⟩ :=
    ImplicitAtlas.Full.GA.Impl.BoundaryExact.boundaryArrow A h O Obd e he eb heb
  refine ⟨φ, ψ, σ, β, ?_, hφ, hK, hσ, heven⟩
  intro x
  by_cases hx : x ∈ A.boundary
  · -- boundary point: `o_{X rel ∂}` has trivial stalk and `ψ_x` is bijective.
    haveI : Subsingleton (HA.aroundSections (relativeOpen A O) {x}) :=
      relativeOpen_stalk_boundary A O hx
    have hbij := hboundary ⟨x, hx⟩
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, hbij.2⟩
    intro y
    constructor
    · intro hy
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact hbij.1 ((map_zero _).trans hy.symm)
    · rintro ⟨z, rfl⟩
      rw [show z = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  · -- interior point: `i_* o_{∂X}` has trivial stalk and `φ_x` is bijective.
    haveI : Subsingleton (HA.aroundSections (HA.directOpen (boundaryInclusion A) Obd.openModule) {x}) :=
      boundaryDirect_stalk_interior A Obd hx
    refine ⟨(hinterior x hx).1, ?_, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    exact fun y => ⟨fun _ => (hinterior x hx).2 y, fun _ => Subsingleton.elim _ _⟩

end ImplicitAtlas.Full.GA.Impl.BoundaryRestriction
end
