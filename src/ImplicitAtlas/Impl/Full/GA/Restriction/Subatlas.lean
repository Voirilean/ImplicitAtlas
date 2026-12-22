import Mathlib
import ImplicitAtlas.Specs.Full.GA.Restriction

/-!
# Finite subatlases and restriction (card GA05, proofs)

Pardon 5.1.1, 5.2.1:

* `finiteSubatlasExists`: a finite subatlas exists by compactness (the sets `A.regularImage I`
  are open and cover `X`).
* `isSubatlas_mono`, `finiteSubatlasUnion`: supersets and finite unions of subatlases are subatlases.
* `isSubatlas_of_restrictionValid`: if the restricted data of `S` satisfy the atlas axioms, then the
  covering condition holds, i.e. `S` is a subatlas.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d)

theorem isSubatlas_mono {S T : Set ι} (hST : S ⊆ T) (h : IsSubatlas A S) : IsSubatlas A T :=
  fun x => by
    obtain ⟨I, hI, hx⟩ := h x
    exact ⟨I, hI.trans hST, hx⟩

theorem isSubatlas_univ : IsSubatlas A (Set.univ : Set ι) :=
  fun x => by
    obtain ⟨I, hI⟩ := A.cover x
    exact ⟨I, Set.subset_univ _, hI⟩

/-- Finite unions of finite subatlases are finite subatlases. -/
theorem finiteSubatlasUnion : FiniteSubatlasUnion A := fun S T hS _ =>
  isSubatlas_mono A (by exact_mod_cast (Finset.subset_union_left : S ⊆ S ∪ T)) hS

/-- **Pardon 5.1.1**: a finite subatlas exists, by compactness. -/
theorem finiteSubatlasExists : FiniteSubatlasExists A := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun I : Finset ι => A.regularImage I)
    A.regularImage_open (fun x _ => by
      obtain ⟨I, hI⟩ := A.cover x
      exact Set.mem_iUnion.2 ⟨I, hI⟩)
  refine ⟨t.biUnion id, fun x => ?_⟩
  obtain ⟨I, hIt, hxI⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨I, by exact_mod_cast Finset.subset_biUnion_of_mem id hIt, hxI⟩

/-- If the restriction to `S` is an atlas, then `S` satisfies the covering axiom. -/
theorem isSubatlas_of_restrictionValid {S : Set ι} (h : RestrictionValid A S) :
    IsSubatlas A S := by
  intro x
  obtain ⟨I', y, hyreg, hy⟩ := h.2.2.2 x
  obtain ⟨hI, z, hψ⟩ := hy
  refine ⟨upSet S I', ?_, y, hyreg, Finset.empty_subset _, ?_, ?_⟩
  · intro b hb
    exact (mem_upSet.1 hb).1
  · exact (Set.ext_iff.1 (extraZero_restrict A.charts ∅ I') y).1 z
  · exact hψ

end ImplicitAtlas.Full.GA

end
