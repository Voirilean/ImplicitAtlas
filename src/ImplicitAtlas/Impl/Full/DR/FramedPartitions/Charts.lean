import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Aux

/-!
# Local charts and closed chart covers

From `finiteLocal F` on a compact Hausdorff space we extract a finite family of local charts
with a finite closed cover subordinate to the charts (shrinking the open cover by normality).
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A local chart is an open set with a rank and a trivialization compatible with all compact
restrictions inside it (`finiteLocal`). -/
structure LocalChart (F : HA.OnCompacts R X) where
  U : Set X
  isOpen_U : IsOpen U
  rank : ℕ
  coord : ∀ K : KSet X, K.1 ⊆ U →
    (F.obj K ≃ₗ[R] LocallyConstant ↥K.1 (Fin rank → R))
  natural : ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U) (z : F.obj K) (y : ↥L.1),
    coord L (h.trans g) (F.res K L h z) y = coord K g z ⟨y.val, h y.property⟩

/-- A finite family of local charts together with a subordinate finite closed cover. -/
structure ChartCover (F : HA.OnCompacts R X) where
  ι : Type
  fintype : Fintype ι
  decEq : DecidableEq ι
  chart : ι → LocalChart F
  C : ι → Set X
  isClosed_C : ∀ i, IsClosed (C i)
  subset_C : ∀ i, C i ⊆ (chart i).U
  cover_C : ∀ x : X, ∃ i, x ∈ C i

namespace LocalChart

/-- A local chart yields a frame on every set `S` whose closure is contained in its open set
(more precisely, whenever `S ⊆ U`). -/
def frame {R X : Type} [CommRing R] [TopologicalSpace X] {F : HA.OnCompacts R X}
    (c : LocalChart F) {S : Set X} (hS : S ⊆ c.U) : Frame F S where
  rank := c.rank
  coord := fun K hK => c.coord K (hK.trans hS)
  natural := fun K L h g z y => c.natural K L h (g.trans hS) z y

end LocalChart

variable [CompactSpace X] [T2Space X] {F : HA.OnCompacts R X}

/-- A local chart through every point, from `finiteLocal`. -/
theorem exists_localChart (hl : finiteLocal F) (x : X) : ∃ c : LocalChart F, x ∈ c.U := by
  obtain ⟨U, n, hU, hx, e, he⟩ := hl x
  exact ⟨⟨U, hU, n, e, he⟩, hx⟩

/-- On a compact Hausdorff space, a locally finite-type module diagram admits a finite chart
cover subordinated to a closed cover. -/
theorem exists_chartCover (hl : finiteLocal F) : Nonempty (ChartCover F) := by
  classical
  haveI : NormalSpace X := by
    haveI : R1Space X := T2Space.r1Space
    exact inferInstance
  let chartAt : X → LocalChart F := fun x =>
    Classical.choose (exists_localChart hl x)
  have hchartAt : ∀ x : X, x ∈ (chartAt x).U := fun x =>
    Classical.choose_spec (exists_localChart hl x)
  have hcoverU : Set.univ ⊆ ⋃ x : X, (chartAt x).U := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hchartAt x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (chartAt x).U)
    (fun x => (chartAt x).isOpen_U) hcoverU
  let ι : Type := ↥t
  let chart : ι → LocalChart F := fun i => chartAt i.1
  let U : ι → Set X := fun i => (chart i).U
  have hUo : ∀ i, IsOpen (U i) := fun i => (chart i).isOpen_U
  have hcov : Set.univ ⊆ ⋃ i ∈ (Finset.univ : Finset ι), U i := by
    intro x hx
    have hx' := ht (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx'
    obtain ⟨y, hyt, hxy⟩ := hx'
    rw [Set.mem_iUnion₂]
    exact ⟨⟨y, hyt⟩, Finset.mem_univ _, hxy⟩
  obtain ⟨C, hCclosed, hCsub, hCcov⟩ :=
    FramedAux.exists_closed_cover_subset (X := X) (Finset.univ : Finset ι) U hUo hcov
  refine ⟨{
    ι := ι
    fintype := inferInstance
    decEq := inferInstance
    chart := chart
    C := C
    isClosed_C := fun i => hCclosed i (Finset.mem_univ i)
    subset_C := fun i => hCsub i (Finset.mem_univ i)
    cover_C := fun x => ?_ }⟩
  have hx := hCcov (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨i, hi⟩

end ImplicitAtlas.Full.DR
end
