import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeCycle

/-! # Restricting regular sections to the boundary
Pardon, Definition 4.1.3, (A.6.3) and (A.6.7).
-/

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ}

/-- Forget that both the base and chart points lie on the boundary. -/
def edgeLiftZero (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (z : RegularZero (boundaryAtlas A h) I) : RegularZero A I where
  base := z.base.val
  chart := ⟨z.chart.val.val, z.chart.property⟩
  foot := by
    obtain ⟨i, j, k⟩ := z.foot
    exact ⟨i, j, congrArg Subtype.val k⟩

/-- A single compact neighbourhood works for all obstruction-line arguments.
For each argument, its representing cycle restricts by the boundary map. -/
theorem edgeRegularSection (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (R : Type) [CommRing R] (I : Finset ι)
    (S : Set (RegularZero A I)) (S' : Set (RegularZero (boundaryAtlas A h) I))
    (hS : ∀ z ∈ S', edgeLiftZero A h I z ∈ S)
    (t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R)
    (ht : IsRegularSection A I R S t) :
    IsRegularSection (boundaryAtlas A h) I R S'
      (fun z => (edgeLine A h R I z.1.chart).toLinearMap ∘ₗ
        t ⟨edgeLiftZero A h I z.1, hS z.1 z.2⟩) := by
  intro z₀
  obtain ⟨K, hK, hc⟩ := ht ⟨edgeLiftZero A h I z₀.1, hS z₀.1 z₀.2⟩
  refine ⟨edgeKSet A h I K, edgeKSet_interior A h I K z₀.1.chart hK, ?_⟩
  intro w
  obtain ⟨c, hrep⟩ := hc w
  obtain ⟨c', htrans⟩ := edgeReliefCycle A h R I K c
  refine ⟨c', ?_⟩
  intro z hz
  let u : S := ⟨edgeLiftZero A h I z.1, hS z.1 z.2⟩
  have hu : u.1.chart ∈ K.1 := (mem_edgeKSet A h I K z.1.chart).mp hz
  exact htrans z.1.chart hz hu (t u w) (hrep u hu)

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
