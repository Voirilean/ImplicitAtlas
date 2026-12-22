import ImplicitAtlas.Specs.ChartData
import ImplicitAtlas.Specs.KPresheaf

/-!
# Deformation to the normal cone

Pardon, Definition 4.2.1, for a finite implicit atlas without boundary
and with trivial covering groups. Both spaces carry the subspace topology.
-/

noncomputable section
namespace ImplicitAtlas

variable {ι : Type} [Fintype ι]

/-- Indices of the strictly positive deformation parameters. -/
def positiveIndex (t : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun a => 0 < t a)

@[simp] theorem mem_positiveIndex {t : ι → ℝ} {a : ι} :
    a ∈ positiveIndex t ↔ 0 < t a := by
  simp [positiveIndex]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [DecidableEq ι] {d : ℤ} (A : Atlas X ι d) (I J : Finset ι)

/-- The space indexed by I and J. We extend it by the empty space for
non-inclusions. The obstruction vector has one entry for every atlas index. -/
def deformation : Set (((a : ι) → VFC.Rn (A.charts.dim a)) ×
    (ι → ℝ) × A.charts.space J) :=
  {p | I ⊆ J ∧ p.2.2 ∈ A.charts.reg J ∧
    (∀ a, 0 ≤ p.2.1 a) ∧ (∀ a, a ∉ I → p.2.1 a = 0) ∧
    (∀ a : ↥J, A.charts.coord J a p.2.2 = p.2.1 a.val • p.1 a.val) ∧
    ∃ y ∈ A.charts.reg (positiveIndex p.2.1),
      Foot A.charts A.transitions (positiveIndex p.2.1) J p.2.2 y}

/-- Support over K imposes no further condition on the parameters. -/
def deformationSupport (K : KSet X) : Set ↥(deformation A I J) :=
  {p | p.val.1 = 0 ∧
    ∃ x ∈ K.1, Foot A.charts A.transitions ∅ J p.val.2.2 (A.base x)}

theorem deformation_eq_empty (h : ¬ I ⊆ J) : deformation A I J = ∅ :=
  Set.Subset.antisymm (fun _ hp => (h hp.1).elim) (Set.empty_subset _)

variable {A I J} (p : ↥(deformation A I J))

/-- The positive-index chart is intermediate between the base and I. -/
theorem deformation_positive_subset : positiveIndex p.val.2.1 ⊆ I := by
  intro a ha
  by_contra hn
  exact (ne_of_gt (mem_positiveIndex.mp ha)) (p.property.2.2.2.1 a hn)

/-- On the complement of the positive indices, the coordinate equation
puts the point in the domain of the footprint homeomorphism. -/
theorem deformation_extraZero :
    p.val.2.2 ∈ extraZero A.charts (positiveIndex p.val.2.1) J := by
  intro a ha
  have ht : p.val.2.1 a.val = 0 :=
    le_antisymm (le_of_not_gt (mt mem_positiveIndex.mpr ha)) (p.property.2.2.1 a.val)
  rw [p.property.2.2.2.2.1 a, ht, zero_smul]

/-- Vanishing of the obstruction vector allows projection all the way
to the empty chart, even when some parameters are positive. -/
theorem deformation_base_unique (he : p.val.1 = 0) :
    ∃! x : X, Foot A.charts A.transitions ∅ J p.val.2.2 (A.base x) := by
  have hz : p.val.2.2 ∈ extraZero A.charts ∅ J := by
    intro a _
    rw [p.property.2.2.2.2.1 a, he, Pi.zero_apply, smul_zero]
  let h := Finset.empty_subset J
  let z := (A.transitions.psi ∅ J h ⟨p.val.2.2, hz⟩).val
  refine ⟨A.base.symm z, ⟨h, hz, (A.base.apply_symm_apply z).symm⟩, ?_⟩
  rintro y ⟨_, _, hy⟩
  exact A.base.injective (hy.symm.trans (A.base.apply_symm_apply z).symm)

end ImplicitAtlas
end
