/-
Impl layer of card VA01 (Pardon, Def. 4.2.1 and (4.2.1)).

The definitions (`positiveIndex`, `deform`, `supp`, `boundaryPart`, `face`, the `Γ_𝒜`-action
`deformAct`, the structure maps `deformMap`) together with their basic theory and the
statements to be proven downstream all live in `Specs.Full.VA.EquivariantDeformation`.
This module re-exports that namespace and records two immediate consequences that are
used repeatedly by the downstream cards (VA02–VA05).
-/
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation

namespace ImplicitAtlas.Full.VA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- For a nonnegative parameter vector `t` the positive index set (Def. 4.2.1) is the complement
of its zero set. -/
theorem positiveIndex_compl (t : ι → ℝ) (ht : ∀ a, 0 ≤ t a) :
    positiveIndex t = Finset.univ.filter (fun a => t a ≠ 0) := by
  ext a
  simp only [mem_positiveIndex, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne (ht a) (Ne.symm h)⟩

/-- Points of the face `{t_α = 0}` (one of the "remaining faces" of Lemma 4.3.1, which are
distinct from the atlas boundary `boundaryPart`) have vanishing `α`-parameter. -/
theorem deform_mem_face_iff (a : ι) (p : ↥(deform A I J)) :
    p ∈ face A I J a ↔ a ∉ positiveIndex p.val.2.1 := by
  simp only [mem_face, mem_positiveIndex]
  constructor
  · intro h; rw [h]; exact fun hc => lt_irrefl 0 hc
  · intro h; rcases le_or_lt (p.val.2.1 a) 0 with hle | hlt
    · exact le_antisymm hle (deform_nonneg A I J p a)
    · exact False.elim (h hlt)

end ImplicitAtlas.Full.VA
