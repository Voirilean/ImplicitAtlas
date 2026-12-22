import ImplicitAtlas.Specs.TwoChartFootprints

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : ℤ} (A : Atlas X Bool d)

theorem verify_d37_pair (i : Bool) (z : A.charts.space Finset.univ) :
    pairCoord A i z = A.charts.coord Finset.univ ⟨i, Finset.mem_univ _⟩ z := rfl
theorem verify_d37_outer (i : Bool) (x : A.charts.space {i}) :
    outerCoord A i x = A.charts.coord {i} ⟨i, by simp⟩ x := rfl
theorem verify_d37_foot (i : Bool) (z : ↥{z | pairCoord A (!i) z = 0}) :
    Foot A.charts A.transitions {i} Finset.univ z.val (pairLeg A i z) := pairLeg_foot A i z
theorem verify_d37_open (i : Bool) : Topology.IsOpenEmbedding (pairLeg A i) := pairLeg_open A i

end ImplicitAtlas
end
