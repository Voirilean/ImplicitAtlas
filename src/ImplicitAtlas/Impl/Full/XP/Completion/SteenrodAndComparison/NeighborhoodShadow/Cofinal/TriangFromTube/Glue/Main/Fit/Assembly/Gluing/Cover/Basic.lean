import ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

/-!
# Gluing one chart simplex: the compact sets are covered

`C` lies in the interior of `g '' |F|`, which is the image of the chart side of the pushout.
`D` lies in the image under `e.symm` of the open simplex, an open set which is contained in the
image of the simplex side (the two formulas of the glued map agree on the overlap).
-/

open scoped Classical Manifold ContDiff Topology BigOperators

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Cover

open ImplicitAtlas.Specs.Full.XP.TrfFitting ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

/-- An affinely independent family of `n + 1` points of `ℝⁿ` maps the open standard simplex
onto an open set. -/
theorem isOpen_lin_openSimplex {n : ℕ} (r : Fin (n + 1) → VFC.Rn n)
    (hr : AffineIndependent ℝ r) :
    IsOpen (lin r '' {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}) := by
  have htop : affineSpan ℝ (Set.range r) = ⊤ :=
    hr.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  let bas : AffineBasis (Fin (n + 1)) ℝ (VFC.Rn n) := ⟨r, hr, htop⟩
  have h : lin r '' {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} =
      ⋂ i, {x | 0 < bas.coord i x} := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨w, ⟨hw, h1⟩, rfl⟩ i
      have e : lin r w = Finset.univ.affineCombination ℝ bas w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ h1]
        rfl
      rw [e, bas.coord_apply_combination_of_mem (Finset.mem_univ i) h1]
      exact hw i
    · intro hx
      exact ⟨fun i => bas.coord i x, ⟨hx, bas.sum_coord_apply_eq_one x⟩,
        bas.linear_combination_coord_eq_self x⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (bas.coord i).continuous_of_finiteDimensional

/-- The compact sets `C` and `D` lie in the interior of the glued realization. -/
theorem cover_step : CoverStep := by
  intro B _ _ _ _ n _ _ V _ F g hi W _ P
  have hGa : real P.Ga ⊆ real (gluedComplex P) := by
    intro z hz
    simp only [real, Set.mem_iUnion] at hz ⊢
    obtain ⟨A, hA, h⟩ := hz
    exact ⟨A, Finset.mem_union_left _ hA, h⟩
  have hGb : real P.Gb ⊆ real (gluedComplex P) := by
    intro z hz
    simp only [real, Set.mem_iUnion] at hz ⊢
    obtain ⟨A, hA, h⟩ := hz
    exact ⟨A, Finset.mem_union_right _ hA, h⟩
  have hC : g '' real F ⊆ gluedMap P g hi.e '' real (gluedComplex P) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := P.bij_a.surjOn hy
    exact ⟨z, hGa hz, if_pos hz⟩
  have hO := isOpen_lin_openSimplex hi.r hi.r_ind
  have hOt : lin hi.r '' {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1} ⊆
      hi.e.target := by
    refine Set.Subset.trans (Set.image_subset _ fun w hw => ?_) hi.r_sub
    exact ⟨fun i => (hw.1 i).le, hw.2⟩
  have hU : IsOpen (hi.e.symm '' (lin hi.r ''
      {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1})) :=
    hi.e.symm.isOpen_image_of_subset_source hO (by simpa using hOt)
  have hD : hi.e.symm '' (lin hi.r ''
        {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}) ⊆
      gluedMap P g hi.e '' real (gluedComplex P) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hwr : w ∈ real (simplexComplex (Fin (n + 1))) := by
      simp only [real, Set.mem_iUnion]
      exact ⟨Finset.univ, by simp [simplexComplex], fun i => (hw.1 i).le, hw.2,
        fun i _ => Finset.mem_univ i⟩
    obtain ⟨z, hz, hzw⟩ := P.bij_b.surjOn hwr
    refine ⟨z, hGb hz, ?_⟩
    unfold gluedMap
    split_ifs with ha
    · have h := (P.glue z ha z hz).1 rfl
      have h1 := hi.F₁_affine _ h.1
      rw [← hzw, ← h.2, ← h1.2, hi.e.left_inv h1.1]
    · rw [hzw]
  rintro x (hx | hx)
  · exact interior_mono hC (hi.C_sub hx)
  · exact interior_maximal hD hU (hi.D_sub hx)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Cover

end
