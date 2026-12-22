import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeRegular

open CategoryTheory TopologicalSpace
noncomputable section
namespace ImplicitAtlas.Full.GA
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}

example (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (z : RegularZero (boundaryAtlas A h) I) :
    Impl.BoundaryExact.edgeLiftZero A h I z =
      { base := z.base.val
        chart := ⟨z.chart.val.val, z.chart.property⟩
        foot := by obtain ⟨i, j, k⟩ := z.foot; exact ⟨i, j, congrArg Subtype.val k⟩ } := rfl

example (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (S : Set (RegularZero A I)) (S' : Set (RegularZero (boundaryAtlas A h) I))
    (hS : ∀ z ∈ S', Impl.BoundaryExact.edgeLiftZero A h I z ∈ S)
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (ht : IsRegularSection A I R S t) :
    IsRegularSection (boundaryAtlas A h) I R S'
      (fun z => (Impl.BoundaryExact.edgeLine A h R I z.1.chart).toLinearMap ∘ₗ
        t ⟨Impl.BoundaryExact.edgeLiftZero A h I z.1, hS z.1 z.2⟩) :=
  Impl.BoundaryExact.edgeRegularSection A h R I S S' hS t ht

end ImplicitAtlas.Full.GA
end
