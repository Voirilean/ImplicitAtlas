import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

/-!
# Column decomposition and filtration for augmented chains (`EQ_MF_AUG_FILTER`)

Constructs the column inclusion `inclK` and projection `projK` between
`augmentedChainK Y A X k n` and `augmentedChain Y A X n`, proves their basic
orthogonality and finite-sum reconstruction properties, verifies compatibility with
the vertical and horizontal differentials, and shows that all operators preserve
the constant-generator submodules.
-/

noncomputable section
set_option maxHeartbeats 800000

open Classical

namespace ImplicitAtlas.Full.EQ.MFAugFilter

open ImplicitAtlas.Full.EQ

/-- Total simplicial degree `|k| = ∑_a k a` of a multi-degree `k : A →₀ ℕ`. -/
abbrev colDeg {A : Type} (k : A →₀ ℕ) : ℕ :=
  k.sum (fun _ m => m)

section ColumnOps

variable {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X]

/-- Inclusion of the `k`-column into the total augmented chain group. -/
def inclK (k : A →₀ ℕ) (n : ℕ) :
    augmentedChainK Y A X k n →ₗ[ℤ] augmentedChain Y A X n :=
  DirectSum.toModule ℤ (AugmentedGenKN Y A X k n) (augmentedChain Y A X n) fun g =>
    DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g.1

/-- Projection from the total augmented chain group onto the `k`-column. -/
def projK (k : A →₀ ℕ) (n : ℕ) :
    augmentedChain Y A X n →ₗ[ℤ] augmentedChainK Y A X k n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X n) (augmentedChainK Y A X k n) fun g =>
    if hk : g.1.k = k then
      DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩
    else 0

@[simp] theorem inclK_lof (k : A →₀ ℕ) (n : ℕ) (g : AugmentedGenKN Y A X k n)
    (ω : AugmentedOr Y A X g.1.1) :
    inclK Y A X k n
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) g ω) =
    DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g.1 ω := by
  unfold inclK
  rw [DirectSum.toModule_lof]

@[simp] theorem projK_lof_eq (k : A →₀ ℕ) (n : ℕ) (g : AugmentedGenN Y A X n)
    (hk : g.1.k = k) (ω : AugmentedOr Y A X g.1) :
    projK Y A X k n
      (DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g ω) =
    DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω := by
  unfold projK
  rw [DirectSum.toModule_lof, dif_pos hk]

@[simp] theorem projK_lof_ne (k : A →₀ ℕ) (n : ℕ) (g : AugmentedGenN Y A X n)
    (hk : g.1.k ≠ k) (ω : AugmentedOr Y A X g.1) :
    projK Y A X k n
      (DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g ω) = 0 := by
  unfold projK
  rw [DirectSum.toModule_lof, dif_neg hk, LinearMap.zero_apply]

theorem projK_inclK_self (k : A →₀ ℕ) (n : ℕ) (y : augmentedChainK Y A X k n) :
    projK Y A X k n (inclK Y A X k n y) = y := by
  refine DirectSum.induction_on y (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  rcases g with ⟨g, hk⟩
  change projK Y A X k n (inclK Y A X k n
    (DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω)) =
    DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω
  rw [inclK_lof, projK_lof_eq Y A X k n g hk]

theorem projK_inclK_ne {k k' : A →₀ ℕ} (hne : k ≠ k') (n : ℕ) (y : augmentedChainK Y A X k n) :
    projK Y A X k' n (inclK Y A X k n y) = 0 := by
  refine DirectSum.induction_on y (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv, add_zero])
  rcases g with ⟨g, hk⟩
  change projK Y A X k' n (inclK Y A X k n
    (DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω)) = 0
  rw [inclK_lof, projK_lof_ne Y A X k' n g (by rw [hk]; exact hne)]

/-- Finite set of multi-degrees appearing in the support of a chain `x`. -/
def suppK {n : ℕ} (x : augmentedChain Y A X n) : Finset (A →₀ ℕ) :=
  (DFinsupp.support x).image (fun g => g.1.k)

theorem projK_eq_zero_of_not_mem_suppK {n : ℕ} (x : augmentedChain Y A X n)
    {k : A →₀ ℕ} (hk : k ∉ suppK Y A X x) :
    projK Y A X k n x = 0 := by
  have hx : x = ∑ g ∈ DFinsupp.support x,
      DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g (x g) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hx, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hne : g.1.k ≠ k := by
    intro heq
    exact hk (Finset.mem_image.mpr ⟨g, hg, heq⟩)
  exact projK_lof_ne Y A X k n g hne (x g)

theorem eq_sum_inclK_projK {n : ℕ} (x : augmentedChain Y A X n) :
    x = ∑ k ∈ suppK Y A X x, inclK Y A X k n (projK Y A X k n x) := by
  have hx : x = ∑ g ∈ DFinsupp.support x,
      DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g (x g) :=
    (DFinsupp.sum_single (f := x)).symm
  conv_lhs => rw [hx]
  conv_rhs =>
    arg 2; ext k
    rw [hx, map_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_eq_single g.1.k]
  · rw [projK_lof_eq Y A X g.1.k n g rfl, inclK_lof]
  · intro k _ hne
    rw [projK_lof_ne Y A X k n g hne.symm, map_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_image.mpr ⟨g, hg, rfl⟩))

theorem eq_zero_of_projK_eq_zero {n : ℕ} (x : augmentedChain Y A X n)
    (h : ∀ k, projK Y A X k n x = 0) : x = 0 := by
  rw [eq_sum_inclK_projK Y A X x]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [h k, map_zero]

theorem projK_eq_zero_of_lt {n : ℕ} (x : augmentedChain Y A X n)
    {k : A →₀ ℕ} (hlt : n < colDeg k) :
    projK Y A X k n x = 0 := by
  refine DirectSum.induction_on x (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
  change projK Y A X k n
    (DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun p => AugmentedOr Y A X p.1) g ω) = 0
  have hne : g.1.k ≠ k := by
    intro heq
    have hdeg : (Y.toFaceIndex.obj g.1.i).topDim + colDeg g.1.k = n := g.2
    rw [heq] at hdeg
    omega
  exact projK_lof_ne Y A X k n g hne ω

/-! ### Compatibility with vertical and horizontal differentials -/

theorem diff_inclK (k : A →₀ ℕ) (n : ℕ) (y : augmentedChainK Y A X k (n + 1)) :
    augmentedDiff Y A X n (inclK Y A X k (n + 1) y) =
      inclK Y A X k n (augmentedDiffK Y A X k n y) := by
  refine DirectSum.induction_on y (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv])
  rcases g with ⟨g, hk⟩
  letI : Fintype (Y.toFaceIndex.face g.1.i) := @Fintype.ofFinite _ (Y.valid.1 g.1.i).2.1
  change augmentedDiff Y A X n (inclK Y A X k (n + 1)
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (n + 1))
        (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω)) =
    inclK Y A X k n (augmentedDiffK Y A X k n
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (n + 1))
        (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω))
  rw [inclK_lof]
  unfold augmentedDiff augmentedDiffK
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  unfold augmentedDiffGen augmentedDiffGenK
  dsimp only
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.coeFn_sum, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hcond : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.i s)).topDim + 1 =
      (Y.toFaceIndex.obj g.1.i).topDim ∧
      Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.i s) ×
        ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.toFaceIndex.incl g.1.i s z.1, z.2))
  · rw [dif_pos hcond, dif_pos hcond, LinearMap.comp_apply, LinearMap.comp_apply, inclK_lof]
  · rw [dif_neg hcond, dif_neg hcond, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem projK_diff (k : A →₀ ℕ) (n : ℕ) (x : augmentedChain Y A X (n + 1)) :
    projK Y A X k n (augmentedDiff Y A X n x) =
      augmentedDiffK Y A X k n (projK Y A X k (n + 1) x) := by
  conv_lhs => rw [eq_sum_inclK_projK Y A X x]
  rw [map_sum, map_sum]
  by_cases hk : k ∈ suppK Y A X x
  · rw [Finset.sum_eq_single k]
    · rw [diff_inclK, projK_inclK_self]
    · intro k' _ hne
      rw [diff_inclK, projK_inclK_ne Y A X hne]
    · intro hnot; exact False.elim (hnot hk)
  · rw [projK_eq_zero_of_not_mem_suppK Y A X x hk, map_zero]
    refine Finset.sum_eq_zero fun k' hk' => ?_
    have hne : k' ≠ k := fun heq => hk (heq ▸ hk')
    rw [diff_inclK, projK_inclK_ne Y A X hne]

theorem projK_horiz_lof_eq_zero_of_le (h : AugmentedHorizontal Y A X)
    (n : ℕ) (g : AugmentedGenN Y A X (n + 1)) (ω : AugmentedOr Y A X g.1)
    {k' : A →₀ ℕ} (hle : colDeg g.1.k ≤ colDeg k') :
    projK Y A X k' n (h.d n
      (DirectSum.lof ℤ (AugmentedGenN Y A X (n + 1)) (fun p => AugmentedOr Y A X p.1) g ω)) = 0 := by
  rw [h.d_eq n]
  letI := h.indexOrder
  unfold augmentedHorizDiff
  rw [DirectSum.toModule_lof]
  unfold augmentedHorizGen
  rw [LinearMap.coeFn_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.coeFn_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases ha : 0 < g.1.k a
  · rw [dif_pos ha, LinearMap.smul_apply, map_smul]
    have hne : augDec g.1.k a ≠ k' := by
      intro heq
      have hsum := augDec_sum g.1.k a ha
      rw [heq] at hsum
      dsimp only [colDeg] at hle
      omega
    rw [projK_lof_ne Y A X k' n _ hne, smul_zero]
  · rw [dif_neg ha, LinearMap.zero_apply, map_zero]

theorem projK_horiz_inclK_eq_zero_of_le (h : AugmentedHorizontal Y A X)
    (n : ℕ) {k k' : A →₀ ℕ} (hle : colDeg k ≤ colDeg k')
    (y : augmentedChainK Y A X k (n + 1)) :
    projK Y A X k' n (h.d n (inclK Y A X k (n + 1) y)) = 0 := by
  refine DirectSum.induction_on y (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv, add_zero])
  rcases g with ⟨g, hk⟩
  change projK Y A X k' n (h.d n (inclK Y A X k (n + 1)
    (DirectSum.lof ℤ (AugmentedGenKN Y A X k (n + 1))
      (fun p => AugmentedOr Y A X p.1.1) ⟨g, hk⟩ ω))) = 0
  rw [inclK_lof]
  exact projK_horiz_lof_eq_zero_of_le Y A X h n g ω (by rw [hk]; exact hle)

theorem projK_horiz_eq_zero_of_bounded (h : AugmentedHorizontal Y A X)
    (p n : ℕ) (x : augmentedChain Y A X (n + 1))
    (hx : ∀ k, p < colDeg k → projK Y A X k (n + 1) x = 0)
    {k' : A →₀ ℕ} (hge : p ≤ colDeg k') :
    projK Y A X k' n (h.d n x) = 0 := by
  conv_lhs => rw [eq_sum_inclK_projK Y A X x]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hgt : p < colDeg k
  · rw [hx k hgt, map_zero, map_zero, map_zero]
  · exact projK_horiz_inclK_eq_zero_of_le Y A X h n (by omega) _

/-! ### Constant-generator submodules -/

/-- Constant-generator submodule in the total augmented chain group. -/
def constSub (n : ℕ) : Submodule ℤ (augmentedChain Y A X n) :=
  Submodule.span ℤ
    {x : augmentedChain Y A X n | ∃ g : AugmentedGenN Y A X n,
      (∀ (m : Y.toFaceIndex.cell g.1.i) (v w : (a : A) → mfSimplex (g.1.k a)),
        g.1.f (m, v) = g.1.f (m, w)) ∧
      x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenN Y A X n)
        (fun p => AugmentedOr Y A X p.1) g)}

/-- Constant-generator submodule in the `k`-column. -/
def constSubK (k : A →₀ ℕ) (n : ℕ) : Submodule ℤ (augmentedChainK Y A X k n) :=
  Submodule.span ℤ
    {x : augmentedChainK Y A X k n | ∃ g : AugmentedGenKN Y A X k n,
      (∀ (m : Y.toFaceIndex.cell g.1.1.i) (v w : (a : A) → mfSimplex (g.1.1.k a)),
        g.1.1.f (m, v) = g.1.1.f (m, w)) ∧
      x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenKN Y A X k n)
        (fun p => AugmentedOr Y A X p.1.1) g)}

theorem inclK_mem_constSub (k : A →₀ ℕ) (n : ℕ) {y : augmentedChainK Y A X k n}
    (hy : y ∈ constSubK Y A X k n) :
    inclK Y A X k n y ∈ constSub Y A X n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g, hg, ω, rfl⟩
    rw [inclK_lof]
    exact Submodule.subset_span ⟨g.1, hg, ω, rfl⟩
  · rw [map_zero]; exact (constSub Y A X n).zero_mem
  · intro u v _ _ hu hv; rw [map_add]; exact (constSub Y A X n).add_mem hu hv
  · intro c u _ hu; rw [map_smul]; exact (constSub Y A X n).smul_mem c hu

theorem projK_mem_constSubK (k : A →₀ ℕ) (n : ℕ) {x : augmentedChain Y A X n}
    (hx : x ∈ constSub Y A X n) :
    projK Y A X k n x ∈ constSubK Y A X k n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, ω, rfl⟩
    by_cases hk : g.1.k = k
    · rw [projK_lof_eq Y A X k n g hk]
      exact Submodule.subset_span ⟨⟨g, hk⟩, hg, ω, rfl⟩
    · rw [projK_lof_ne Y A X k n g hk]
      exact (constSubK Y A X k n).zero_mem
  · rw [map_zero]; exact (constSubK Y A X k n).zero_mem
  · intro u v _ _ hu hv; rw [map_add]; exact (constSubK Y A X k n).add_mem hu hv
  · intro c u _ hu; rw [map_smul]; exact (constSubK Y A X k n).smul_mem c hu

theorem diff_mem_constSub (n : ℕ) {x : augmentedChain Y A X (n + 1)}
    (hx : x ∈ constSub Y A X (n + 1)) :
    augmentedDiff Y A X n x ∈ constSub Y A X n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, ω, rfl⟩
    letI : Fintype (Y.toFaceIndex.face g.1.i) := @Fintype.ofFinite _ (Y.valid.1 g.1.i).2.1
    unfold augmentedDiff
    rw [DirectSum.toModule_lof]
    unfold augmentedDiffGen
    rw [finsum_eq_sum_of_fintype, LinearMap.coeFn_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hcond : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.i s)).topDim + 1 =
        (Y.toFaceIndex.obj g.1.i).topDim ∧
        Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.i s) ×
          ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.toFaceIndex.incl g.1.i s z.1, z.2))
    · rw [dif_pos hcond, LinearMap.comp_apply]
      refine Submodule.subset_span ⟨_, ?_, LinearMap.mem_range_self _ _⟩
      intro m v w
      exact hg (Y.toFaceIndex.incl g.1.i s m) v w
    · rw [dif_neg hcond, LinearMap.zero_apply]
      exact (constSub Y A X n).zero_mem
  · rw [map_zero]; exact (constSub Y A X n).zero_mem
  · intro u v _ _ hu hv; rw [map_add]; exact (constSub Y A X n).add_mem hu hv
  · intro c u _ hu; rw [map_smul]; exact (constSub Y A X n).smul_mem c hu

theorem horiz_mem_constSub (h : AugmentedHorizontal Y A X) (n : ℕ)
    {x : augmentedChain Y A X (n + 1)} (hx : x ∈ constSub Y A X (n + 1)) :
    h.d n x ∈ constSub Y A X n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, ω, rfl⟩
    rw [h.d_eq n]
    letI := h.indexOrder
    unfold augmentedHorizDiff
    rw [DirectSum.toModule_lof]
    unfold augmentedHorizGen
    rw [LinearMap.coeFn_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [LinearMap.coeFn_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases ha : 0 < g.1.k a
    · rw [dif_pos ha, LinearMap.smul_apply]
      refine (constSub Y A X n).smul_mem _ ?_
      refine Submodule.subset_span ⟨_, ?_, LinearMap.mem_range_self _ _⟩
      intro m v w
      exact hg m (augFace g.1.k a ha j v) (augFace g.1.k a ha j w)
    · rw [dif_neg ha, LinearMap.zero_apply]
      exact (constSub Y A X n).zero_mem
  · rw [map_zero]; exact (constSub Y A X n).zero_mem
  · intro u v _ _ hu hv; rw [map_add]; exact (constSub Y A X n).add_mem hu hv
  · intro c u _ hu; rw [map_smul]; exact (constSub Y A X n).smul_mem c hu

theorem totalDiff_mem_constSub (h : AugmentedHorizontal Y A X) (n : ℕ)
    {x : augmentedChain Y A X (n + 1)} (hx : x ∈ constSub Y A X (n + 1)) :
    augmentedTotalDiff h n x ∈ constSub Y A X n :=
  (constSub Y A X n).add_mem (diff_mem_constSub Y A X n hx) (horiz_mem_constSub Y A X h n hx)

end ColumnOps

end ImplicitAtlas.Full.EQ.MFAugFilter

end
