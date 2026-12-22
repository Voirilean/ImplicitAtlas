import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs

/-!
# Stability of the level filtrations of the merged Čech total complexes

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122), inductive step (merging the first two pieces
of a finite compact cover).  In the notation of `Merged.Defs`:

* `cechD_mem_coarseFil`, `cechD_mem_fineFil`: the cochains vanishing on all simplices of level
  `< k` form a subcomplex of `Tot Č(mergedCover D; F)`, resp. `Tot Č(D; F)`.  Here the
  horizontal part of the total differential only restricts *faces* of a simplex (which have
  smaller level), and the vertical part acts componentwise.
* `refine_mem_fineFil`: the refinement map `cechRefine (mergedCover D) D (mergeFun n)` maps the
  `k`-th piece of the coarse filtration into the `k`-th piece of the fine one.  This is because
  `coarseLevel (T.image (mergeFun n)) = fineLevel T` for every fine simplex `T`
  (`filStable_coarseLevel_image`), and the component of the refinement at `T` is a restriction of
  the coarse component at `T.image (mergeFun n)` (or zero).
* `coarseFil_eq_zero_of_top`, `fineFil_eq_zero_of_top`: every simplex has level `≤ 2n + 1`, so
  at filtration level `k ≥ 2 (n + 1)` the filtrations are zero.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-! ### Levels -/

theorem filStable_coarseLevel_mono {n : ℕ} {S S' : Finset (Fin (n + 1))} (h : S ⊆ S') :
    coarseLevel S ≤ coarseLevel S' := by
  have h1 : (S.filter (fun j => 1 ≤ j.val)).card ≤ (S'.filter (fun j => 1 ≤ j.val)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ h)
  unfold coarseLevel
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · rw [if_pos h0, if_pos (h h0)]
    omega
  · rw [if_neg h0]
    split_ifs <;> omega

theorem filStable_fineLevel_mono {n : ℕ} {T T' : Finset (Fin (n + 2))} (h : T ⊆ T') :
    fineLevel T ≤ fineLevel T' := by
  have h1 : (T.filter (fun j => 2 ≤ j.val)).card ≤ (T'.filter (fun j => 2 ≤ j.val)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ h)
  unfold fineLevel
  by_cases h0 : ∃ j ∈ T, j.val < 2
  · have h0' : ∃ j ∈ T', j.val < 2 := by
      obtain ⟨j, hj, hj2⟩ := h0
      exact ⟨j, h hj, hj2⟩
    rw [if_pos h0, if_pos h0']
    omega
  · rw [if_neg h0]
    split_ifs <;> omega

theorem filStable_mergeFun_val {n : ℕ} (i : Fin (n + 2)) : (mergeFun n i).val = i.val - 1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · refine Fin.cases ?_ (fun l => ?_) k
    · simp
    · simp

/-- The level of the image of a fine simplex in the merged cover is its fine level. -/
theorem filStable_coarseLevel_image {n : ℕ} (T : Finset (Fin (n + 2))) :
    coarseLevel (T.image (mergeFun n)) = fineLevel T := by
  have hfil : (T.image (mergeFun n)).filter (fun j => 1 ≤ j.val) =
      (T.filter (fun j => 2 ≤ j.val)).image (mergeFun n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hj⟩
      refine ⟨i, ⟨hi, ?_⟩, rfl⟩
      rw [filStable_mergeFun_val] at hj
      omega
    · rintro ⟨i, ⟨hi, hi2⟩, rfl⟩
      refine ⟨⟨i, hi, rfl⟩, ?_⟩
      rw [filStable_mergeFun_val]
      omega
  have hcard : ((T.filter (fun j => 2 ≤ j.val)).image (mergeFun n)).card =
      (T.filter (fun j => 2 ≤ j.val)).card := by
    apply Finset.card_image_of_injOn
    intro i hi i' hi' h
    have h1 := filStable_mergeFun_val i
    have h2 := filStable_mergeFun_val i'
    have hi2 : 2 ≤ i.val := (Finset.mem_filter.mp hi).2
    have hi2' : 2 ≤ i'.val := (Finset.mem_filter.mp hi').2
    have h3 : (mergeFun n i).val = (mergeFun n i').val := congrArg Fin.val h
    apply Fin.ext
    omega
  have hmem : ((0 : Fin (n + 1)) ∈ T.image (mergeFun n)) ↔ ∃ j ∈ T, j.val < 2 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hj0⟩
      refine ⟨j, hj, ?_⟩
      have h1 := filStable_mergeFun_val j
      rw [hj0, Fin.val_zero] at h1
      omega
    · rintro ⟨j, hj, hj2⟩
      refine ⟨j, hj, ?_⟩
      apply Fin.ext
      rw [filStable_mergeFun_val, Fin.val_zero]
      omega
  unfold coarseLevel fineLevel
  rw [hfil, hcard]
  by_cases h : ∃ j ∈ T, j.val < 2
  · rw [if_pos h, if_pos (hmem.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hmem.1 h'))]

/-- Every simplex of the merged cover has level at most `2n + 1`. -/
theorem filStable_coarseLevel_le {n : ℕ} (S : Finset (Fin (n + 1))) :
    coarseLevel S ≤ 2 * n + 1 := by
  have hsub : S.filter (fun j => 1 ≤ j.val) ⊆ (Finset.univ : Finset (Fin (n + 1))).erase 0 := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    intro h
    have h2 := hj.2
    rw [h, Fin.val_zero] at h2
    omega
  have hcard : (S.filter (fun j => 1 ≤ j.val)).card ≤ n := by
    calc (S.filter (fun j => 1 ≤ j.val)).card
        ≤ ((Finset.univ : Finset (Fin (n + 1))).erase 0).card := Finset.card_le_card hsub
      _ = n := by simp
  unfold coarseLevel
  split_ifs <;> omega

/-! ### The total differential preserves the level filtrations -/

theorem filStable_cechTotal_d_apply {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (q : ℤ)
    (z : (cechTotal C F).X q) :
    (cechTotal C F).d q (q + 1) z = cechD C F q z := by
  rw [cechTotal_d]
  rfl

theorem filStable_cast_column_apply_zero {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (p : ℕ)
    {i j : ℤ} (e : i = j) (y : CechColumn C F p i)
    (S : {S : Finset (Fin N) // S.card = p + 1}) (hy : y S = 0) :
    (cast (congrArg (CechColumn C F p) e) y) S = 0 := by
  subst e
  exact hy

/-- A cochain vanishing below level `k` for a monotone level function stays so after applying the
total Čech differential. -/
theorem filStable_cechD_vanishing {N : ℕ} (C : CompactCover X N) (F : KPresheaf X)
    (lev : Finset (Fin N) → ℕ) (hlev : ∀ {S S' : Finset (Fin N)}, S ⊆ S' → lev S ≤ lev S')
    (k : ℕ) (q : ℤ) (z : CechGraded C F q)
    (hz : ∀ (p : ℕ) (S : {S : Finset (Fin N) // S.card = p + 1}), lev S.1 < k → z p S = 0) :
    ∀ (p : ℕ) (S : {S : Finset (Fin N) // S.card = p + 1}), lev S.1 < k →
      cechD C F q z p S = 0 := by
  intro p S hS
  cases p with
  | zero =>
    rw [cechD_zero C F q z S, hz 0 S hS, map_zero]
  | succ p =>
    have h1 : (cast (congrArg (CechColumn C F (p + 1))
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (z p))) S = 0 := by
      refine filStable_cast_column_apply_zero C F (p + 1)
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) _ S ?_
      rw [cechHorizontal_apply']
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsub : S.val.erase a.val ⊆ S.val := Finset.erase_subset _ _
      rw [hz p ⟨S.val.erase a.val, by
          rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩
        (lt_of_le_of_lt (hlev hsub) hS), map_zero, smul_zero]
    rw [cechD_succ C F q z p]
    simp only [Pi.add_apply]
    rw [h1, hz (p + 1) S hS, map_zero, smul_zero, add_zero]

theorem cechD_mem_coarseFil (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (hz : z ∈ coarseFil F D k q) :
    (cechTotal (mergedCover D) F).d q (q + 1) z ∈ coarseFil F D k (q + 1) := by
  refine mem_coarseFil.2 (fun p S hS => ?_)
  rw [filStable_cechTotal_d_apply]
  exact filStable_cechD_vanishing (mergedCover D) F coarseLevel filStable_coarseLevel_mono k q z
    (mem_coarseFil.1 hz) p S hS

theorem cechD_mem_fineFil (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal D F).X q) (hz : z ∈ fineFil F D k q) :
    (cechTotal D F).d q (q + 1) z ∈ fineFil F D k (q + 1) := by
  refine mem_fineFil.2 (fun p T hT => ?_)
  rw [filStable_cechTotal_d_apply]
  exact filStable_cechD_vanishing D F fineLevel filStable_fineLevel_mono k q z
    (mem_fineFil.1 hz) p T hT

/-! ### The refinement preserves the level filtrations -/

theorem refine_mem_fineFil (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (hz : z ∈ coarseFil F D k q) :
    (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q z ∈
      fineFil F D k q := by
  refine mem_fineFil.2 (fun p T hT => ?_)
  rw [cechRefine_apply]
  by_cases e : (T.val.image (mergeFun n)).card = p + 1
  · rw [dif_pos e]
    have hlev : coarseLevel (T.val.image (mergeFun n)) < k := by
      rw [filStable_coarseLevel_image]
      exact hT
    rw [mem_coarseFil.1 hz p ⟨T.val.image (mergeFun n), e⟩ hlev, map_zero, smul_zero]
  · rw [dif_neg e]

/-! ### Top filtration level is zero -/

theorem coarseFil_eq_zero_of_top (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : 2 * (n + 1) ≤ k) (q : ℤ) (z : (cechTotal (mergedCover D) F).X q)
    (hz : z ∈ coarseFil F D k q) : z = 0 := by
  have h : (z : CechGraded (mergedCover D) F q) = 0 := by
    funext p S
    refine mem_coarseFil.1 hz p S ?_
    have := filStable_coarseLevel_le S.1
    omega
  exact h

theorem fineFil_eq_zero_of_top (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : 2 * (n + 1) ≤ k) (q : ℤ) (z : (cechTotal D F).X q)
    (hz : z ∈ fineFil F D k q) : z = 0 := by
  have h : (z : CechGraded D F q) = 0 := by
    funext p T
    refine mem_fineFil.1 hz p T ?_
    have := filStable_coarseLevel_le (T.1.image (mergeFun n))
    rw [filStable_coarseLevel_image] at this
    omega
  exact h

end ImplicitAtlas.PhaseOne
end
