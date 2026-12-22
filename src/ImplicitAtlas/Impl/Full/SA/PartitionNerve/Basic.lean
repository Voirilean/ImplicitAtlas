import ImplicitAtlas.Specs.Full.SA.PartitionNerve

/-!
# SA03 (Impl): unordered partitions and the nerve of closure-covering families

Basic consequences of the definitions in `ImplicitAtlas.Specs.Full.SA.PartitionNerve`
(Pardon, Def. A.9.9, (A.9.8)). The statements of Lemma A.9.10 and of the compact-cover /
cofinal statements are NOT proved here (nor anywhere in this card).
-/

namespace ImplicitAtlas.Full.SA

variable {X : Type}

/-- If every piece of `Q` is itself a piece of `P`, then `P` is finer than `Q`. -/
theorem Pieces.le_of_parts_subset {P Q : Pieces X} (h : ∀ F ∈ Q.parts, F ∈ P.parts) : P ≤ Q :=
  fun F hF => ⟨F, h F hF, Set.Subset.rfl⟩

variable [TopologicalSpace X]

/-- The 0-faces (vertices) of the nerve of `P` are exactly the pieces of `P` whose closure is
nonempty (a face is a finite family of pieces whose closures have a common point, (A.9.8)). -/
theorem nerveFaces_zero (P : Pieces X) (T : nerveFaces P 0) :
    ∃ E : ↥P.parts, (closure E.val : Set X).Nonempty := by
  obtain ⟨E, hE⟩ := Finset.card_eq_one.mp (by simpa using T.2.1)
  obtain ⟨x, hx⟩ := T.2.2
  refine ⟨E, x, ?_⟩
  rw [hE] at hx
  exact hx E (Finset.mem_singleton.mpr rfl)

end ImplicitAtlas.Full.SA
