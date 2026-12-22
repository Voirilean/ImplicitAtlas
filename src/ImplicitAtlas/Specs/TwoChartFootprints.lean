import ImplicitAtlas.Specs.ChartData

/-!
# Endpoint footprints for two charts
Pardon §2.3.4, (2.3.3)–(2.3.5), (2.3.13), (2.3.16) and Definition 3.1.1.
We use false for α and true for β, with trivial covering groups.
-/

noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : ℤ} (A : Atlas X Bool d)

/-- The coordinate indexed by i on the common thickening. -/
def pairCoord (i : Bool) :
    C(A.charts.space Finset.univ, VFC.Rn (A.charts.dim i)) :=
  ⟨A.charts.coord Finset.univ ⟨i, Finset.mem_univ _⟩, A.charts.continuous_coord _ _⟩

/-- The corresponding coordinate on the singleton thickening. -/
def outerCoord (i : Bool) : C(A.charts.space {i}, VFC.Rn (A.charts.dim i)) :=
  ⟨A.charts.coord {i} ⟨i, by simp⟩, A.charts.continuous_coord _ _⟩

/-- Among the two coordinates exactly the other one is added to {i}. -/
theorem pairZero_eq (i : Bool) :
    {z | pairCoord A (!i) z = 0} = extraZero A.charts {i} Finset.univ := by
  ext z
  constructor
  · intro hz a ha
    have h : a = (⟨!i, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset Bool)) :=
      Subtype.ext (Bool.eq_not_of_ne (by simpa only [Finset.mem_singleton] using ha))
    subst a
    exact hz
  · intro hz
    exact hz ⟨!i, Finset.mem_univ _⟩ (by simp)

/-- The footprint homeomorphism, with its domain written as the endpoint zero set. -/
def pairFootprint (i : Bool) :
    ↥{z | pairCoord A (!i) z = 0} ≃ₜ ↥(A.charts.footprint {i} Finset.univ) :=
  (Homeomorph.setCongr (pairZero_eq A i)).trans
    (A.transitions.psi {i} Finset.univ (Finset.subset_univ _))

/-- Outer leg, before taking the product with the free obstruction factor. -/
def pairLeg (i : Bool) :
    C(↥{z | pairCoord A (!i) z = 0}, A.charts.space {i}) :=
  ⟨fun z => (pairFootprint A i z).val,
    continuous_subtype_val.comp (pairFootprint A i).continuous⟩

theorem pairLeg_foot (i : Bool) (z : ↥{z | pairCoord A (!i) z = 0}) :
    Foot A.charts A.transitions {i} Finset.univ z.val (pairLeg A i z) :=
  ⟨Finset.subset_univ _, (pairZero_eq A i ▸ z.property :
    z.val ∈ extraZero A.charts {i} Finset.univ), rfl⟩

theorem pairLeg_open (i : Bool) : Topology.IsOpenEmbedding (pairLeg A i) :=
  (A.charts.isOpen_footprint {i} Finset.univ (Finset.subset_univ _)).isOpenEmbedding_subtypeVal.comp
    (pairFootprint A i).isOpenEmbedding

/-- Compatibility axiom (ii) identifies the coordinate retained at this endpoint. -/
theorem outerCoord_pairLeg (i : Bool) (z : ↥{z | pairCoord A (!i) z = 0}) :
    outerCoord A i (pairLeg A i z) = pairCoord A i z.val :=
  A.valid.1.2.2.1 {i} Finset.univ (Finset.subset_univ _) _ _ (pairLeg_foot A i z)
    ⟨i, by simp⟩

end ImplicitAtlas
end
