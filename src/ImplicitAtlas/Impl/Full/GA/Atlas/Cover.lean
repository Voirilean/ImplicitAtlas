import ImplicitAtlas.Specs.Full.GA.Atlas

/-! Consequences of Pardon 3.1.1 (x) and 3.2.1 (i) for the regular footprint cover. -/
noncomputable section
namespace ImplicitAtlas.Full.GA.Atlas

variable {ι X : Type} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  [T2Space X] {d : ℤ} (A : Atlas X ι d)

/-- Regular footprint membership at boundary points can be witnessed by
a regular lift in the marked boundary. -/
theorem mem_boundary_regularImage (I : Finset ι) (x : X) :
    x ∈ A.boundary ∩ A.regularImage I ↔
      ∃ y ∈ A.charts.bd I ∩ A.charts.reg I, Foot A.transitions ∅ I y (A.base x) := by
  have hb := A.compatible.2.2.2.2.2.2
  constructor
  · rintro ⟨hx, y, hy, p⟩
    exact ⟨y, ⟨(hb _ _ _ _ p).2 hx, hy⟩, p⟩
  · rintro ⟨y, ⟨hbdy, hy⟩, p⟩
    exact ⟨(hb _ _ _ _ p).1 hbdy, y, hy, p⟩

/-- Compactness gives finitely many regular footprints, without requiring
the index type of the atlas to be finite. -/
theorem finite_regular_cover :
    ∃ t : Finset (Finset ι), ∀ x : X, ∃ I ∈ t, x ∈ A.regularImage I := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A.regularImage A.regularImage_open
    (fun x _ => Set.mem_iUnion.mpr (A.cover x))
  refine ⟨t, fun x => ?_⟩
  obtain ⟨I, hI, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨I, hI, hx⟩

end ImplicitAtlas.Full.GA.Atlas
end
