import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable

/-!
# Odd step: the simplices of a block

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122), inductive step, odd filtration level
`k = 2m + 1`.  A *block* is a set `V ⊆ Fin n` with `m` elements.  It determines the coarse simplex
`sU V = {0} ∪ (V + 1)` of the merged cover (the only coarse simplices of level exactly `k`) and
the three fine simplices `t0 V = {0} ∪ (V + 2)`, `t1 V = {1} ∪ (V + 2)`, `t01 V = {0, 1} ∪ (V + 2)`
of level exactly `k`, all lying over `sU V` under `mergeFun n`.  This file classifies the simplices
of level exactly `k`, and records the level of a face.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

section Simplices

variable {n : ℕ}

/-- The embedding `i ↦ i + 2` of `Fin n` into `Fin (n + 2)`. -/
def blkG (n : ℕ) (i : Fin n) : Fin (n + 2) := i.succ.succ

theorem blkG_val (i : Fin n) : (blkG n i).val = i.val + 2 := by
  (simp only [blkG, Fin.val_succ]) <;> omega

theorem blkG_injective : Function.Injective (blkG n) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  rw [blkG_val, blkG_val] at this
  omega

theorem val_zero2 : ((0 : Fin (n + 2)) : ℕ) = 0 := by simp
theorem val_one2 : ((1 : Fin (n + 2)) : ℕ) = 1 := by simp

theorem small_cases {j : Fin (n + 2)} (h : j.val < 2) : j = 0 ∨ j = 1 := by
  have : j.val = 0 ∨ j.val = 1 := by omega
  rcases this with h0 | h1
  · left; exact Fin.ext (by rw [h0, val_zero2])
  · right; exact Fin.ext (by rw [h1, val_one2])

theorem exists_blkG {j : Fin (n + 2)} (h : 2 ≤ j.val) : ∃ i : Fin n, blkG n i = j := by
  have hj := j.isLt
  refine ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩
  rw [blkG_val]
  simp only [Fin.val_mk]
  omega

theorem exists_succ' {j : Fin (n + 1)} (h : 1 ≤ j.val) : ∃ i : Fin n, i.succ = j := by
  have hj := j.isLt
  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
  rw [Fin.val_succ]
  simp only [Fin.val_mk]
  omega

/-- The fine simplex `{0} ∪ (V + 2)`. -/
def t0 (V : Finset (Fin n)) : Finset (Fin (n + 2)) := insert 0 (V.image (blkG n))
/-- The fine simplex `{1} ∪ (V + 2)`. -/
def t1 (V : Finset (Fin n)) : Finset (Fin (n + 2)) := insert 1 (V.image (blkG n))
/-- The fine simplex `{0, 1} ∪ (V + 2)`. -/
def t01 (V : Finset (Fin n)) : Finset (Fin (n + 2)) := insert 0 (insert 1 (V.image (blkG n)))
/-- The coarse simplex `{0} ∪ (V + 1)`. -/
def sU (V : Finset (Fin n)) : Finset (Fin (n + 1)) := insert 0 (V.image Fin.succ)

theorem zero_not_mem_img (V : Finset (Fin n)) : (0 : Fin (n + 2)) ∉ V.image (blkG n) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  have := congrArg Fin.val hi
  rw [blkG_val, val_zero2] at this
  omega

theorem one_not_mem_img (V : Finset (Fin n)) : (1 : Fin (n + 2)) ∉ V.image (blkG n) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
  have := congrArg Fin.val hi
  rw [blkG_val, val_one2] at this
  omega

theorem zero_ne_one2 : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  rw [val_zero2, val_one2] at this
  omega

theorem ge2_of_mem_img {V : Finset (Fin n)} {j : Fin (n + 2)} (h : j ∈ V.image (blkG n)) :
    2 ≤ j.val := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
  rw [blkG_val]
  omega

theorem zero_not_mem_t1 (V : Finset (Fin n)) : (0 : Fin (n + 2)) ∉ t1 V := by
  unfold t1
  rw [Finset.mem_insert]
  rintro (h | h)
  · exact zero_ne_one2 h
  · exact zero_not_mem_img V h

theorem one_not_mem_t0 (V : Finset (Fin n)) : (1 : Fin (n + 2)) ∉ t0 V := by
  unfold t0
  rw [Finset.mem_insert]
  rintro (h | h)
  · exact zero_ne_one2 h.symm
  · exact one_not_mem_img V h

/-! ### Cardinalities and images -/

theorem t0_card (V : Finset (Fin n)) : (t0 V).card = V.card + 1 := by
  unfold t0
  rw [Finset.card_insert_of_not_mem (zero_not_mem_img V),
    Finset.card_image_of_injective _ blkG_injective]

theorem t1_card (V : Finset (Fin n)) : (t1 V).card = V.card + 1 := by
  unfold t1
  rw [Finset.card_insert_of_not_mem (one_not_mem_img V),
    Finset.card_image_of_injective _ blkG_injective]

theorem t01_card (V : Finset (Fin n)) : (t01 V).card = V.card + 2 := by
  unfold t01
  have h0 : (0 : Fin (n + 2)) ∉ insert 1 (V.image (blkG n)) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact zero_ne_one2 h
    · exact zero_not_mem_img V h
  rw [Finset.card_insert_of_not_mem h0, Finset.card_insert_of_not_mem (one_not_mem_img V),
    Finset.card_image_of_injective _ blkG_injective]

theorem sU_card (V : Finset (Fin n)) : (sU V).card = V.card + 1 := by
  unfold sU
  have h0 : (0 : Fin (n + 1)) ∉ V.image Fin.succ := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
    exact Fin.succ_ne_zero i hi
  rw [Finset.card_insert_of_not_mem h0, Finset.card_image_of_injective _ (Fin.succ_injective _)]

theorem mergeFun_blkG (i : Fin n) : mergeFun n (blkG n i) = i.succ := mergeFun_succ_succ n i

theorem img_img (V : Finset (Fin n)) :
    (V.image (blkG n)).image (mergeFun n) = V.image Fin.succ := by
  rw [Finset.image_image]
  exact Finset.image_congr (fun i _ => mergeFun_blkG i)

theorem t0_image (V : Finset (Fin n)) : (t0 V).image (mergeFun n) = sU V := by
  unfold t0 sU
  rw [Finset.image_insert, img_img, mergeFun_zero]

theorem t1_image (V : Finset (Fin n)) : (t1 V).image (mergeFun n) = sU V := by
  unfold t1 sU
  rw [Finset.image_insert, img_img, mergeFun_one]

theorem t01_image (V : Finset (Fin n)) : (t01 V).image (mergeFun n) = sU V := by
  unfold t01 sU
  rw [Finset.image_insert, Finset.image_insert, img_img, mergeFun_zero, mergeFun_one]
  all_goals (ext j; simp)

/-! ### Levels -/

theorem filter_insert_small (a : Fin (n + 2)) (ha : a.val < 2) (s : Finset (Fin (n + 2))) :
    (insert a s).filter (fun j => 2 ≤ j.val) = s.filter (fun j => 2 ≤ j.val) := by
  rw [Finset.filter_insert, if_neg (by omega)]

theorem filter_img (V : Finset (Fin n)) :
    (V.image (blkG n)).filter (fun j => 2 ≤ j.val) = V.image (blkG n) := by
  apply Finset.filter_true_of_mem
  intro j hj
  exact ge2_of_mem_img hj

theorem fineLevel_of_small (V : Finset (Fin n)) (T : Finset (Fin (n + 2)))
    (hT : T.filter (fun j => 2 ≤ j.val) = V.image (blkG n)) (hex : ∃ j ∈ T, j.val < 2) :
    fineLevel T = 2 * V.card + 1 := by
  unfold fineLevel
  rw [hT, Finset.card_image_of_injective _ blkG_injective, if_pos hex]

theorem filter_t0 (V : Finset (Fin n)) :
    (t0 V).filter (fun j => 2 ≤ j.val) = V.image (blkG n) := by
  unfold t0
  rw [filter_insert_small _ (by rw [val_zero2]; omega), filter_img]

theorem filter_t1 (V : Finset (Fin n)) :
    (t1 V).filter (fun j => 2 ≤ j.val) = V.image (blkG n) := by
  unfold t1
  rw [filter_insert_small _ (by rw [val_one2]; omega), filter_img]

theorem filter_t01 (V : Finset (Fin n)) :
    (t01 V).filter (fun j => 2 ≤ j.val) = V.image (blkG n) := by
  unfold t01
  rw [filter_insert_small _ (by rw [val_zero2]; omega),
    filter_insert_small _ (by rw [val_one2]; omega), filter_img]

theorem fineLevel_t0 (V : Finset (Fin n)) : fineLevel (t0 V) = 2 * V.card + 1 :=
  fineLevel_of_small V _ (filter_t0 V)
    ⟨0, Finset.mem_insert_self _ _, by rw [val_zero2]; omega⟩

theorem fineLevel_t1 (V : Finset (Fin n)) : fineLevel (t1 V) = 2 * V.card + 1 :=
  fineLevel_of_small V _ (filter_t1 V)
    ⟨1, Finset.mem_insert_self _ _, by rw [val_one2]; omega⟩

theorem fineLevel_t01 (V : Finset (Fin n)) : fineLevel (t01 V) = 2 * V.card + 1 :=
  fineLevel_of_small V _ (filter_t01 V)
    ⟨0, Finset.mem_insert_self _ _, by rw [val_zero2]; omega⟩

theorem filter_sU (V : Finset (Fin n)) :
    (sU V).filter (fun j => 1 ≤ j.val) = V.image Fin.succ := by
  unfold sU
  rw [Finset.filter_insert, if_neg (by simp)]
  apply Finset.filter_true_of_mem
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hj
  rw [Fin.val_succ]
  omega

theorem coarseLevel_sU (V : Finset (Fin n)) : coarseLevel (sU V) = 2 * V.card + 1 := by
  have h0 : (0 : Fin (n + 1)) ∈ sU V := Finset.mem_insert_self _ _
  unfold coarseLevel
  rw [filter_sU, Finset.card_image_of_injective _ (Fin.succ_injective _), if_pos h0]

/-! ### Levels of faces -/

theorem fineLevel_erase_lt_ge2 (T : Finset (Fin (n + 2))) {a : Fin (n + 2)} (ha : a ∈ T)
    (h2 : 2 ≤ a.val) : fineLevel (T.erase a) < fineLevel T := by
  have hmem : a ∈ T.filter (fun j => 2 ≤ j.val) := Finset.mem_filter.2 ⟨ha, h2⟩
  have hc : ((T.erase a).filter (fun j => 2 ≤ j.val)).card + 1 =
      (T.filter (fun j => 2 ≤ j.val)).card := by
    rw [Finset.filter_erase]
    exact Finset.card_erase_add_one hmem
  have hex : (∃ j ∈ T.erase a, j.val < 2) → ∃ j ∈ T, j.val < 2 :=
    fun ⟨j, hj, h⟩ => ⟨j, Finset.mem_of_mem_erase hj, h⟩
  unfold fineLevel
  by_cases h1 : ∃ j ∈ T.erase a, j.val < 2
  · have h2' := hex h1
    rw [if_pos h1, if_pos h2']
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

theorem fineLevel_erase_lt_only (T : Finset (Fin (n + 2))) {a : Fin (n + 2)} (ha : a ∈ T)
    (h : a.val < 2) (honly : ∀ j ∈ T, j.val < 2 → j = a) :
    fineLevel (T.erase a) < fineLevel T := by
  have hc : (T.erase a).filter (fun j => 2 ≤ j.val) = T.filter (fun j => 2 ≤ j.val) := by
    rw [Finset.filter_erase]
    apply Finset.erase_eq_of_not_mem
    intro hm
    have := (Finset.mem_filter.1 hm).2
    omega
  have h1 : ¬ ∃ j ∈ T.erase a, j.val < 2 := by
    rintro ⟨j, hj, hj2⟩
    exact (Finset.ne_of_mem_erase hj) (honly j (Finset.mem_of_mem_erase hj) hj2)
  have h2 : ∃ j ∈ T, j.val < 2 := ⟨a, ha, h⟩
  unfold fineLevel
  rw [if_neg h1, if_pos h2, hc]
  omega

theorem coarseLevel_erase_lt {S : Finset (Fin (n + 1))} {a : Fin (n + 1)} (ha : a ∈ S) :
    coarseLevel (S.erase a) < coarseLevel S := by
  unfold coarseLevel
  by_cases h1 : 1 ≤ a.val
  · have hmem : a ∈ S.filter (fun j => 1 ≤ j.val) := Finset.mem_filter.2 ⟨ha, h1⟩
    have hc : ((S.erase a).filter (fun j => 1 ≤ j.val)).card + 1 =
        (S.filter (fun j => 1 ≤ j.val)).card := by
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one hmem
    have hne : (0 : Fin (n + 1)) ≠ a := by
      intro h'
      rw [← h'] at h1
      simp at h1
    by_cases h : (0 : Fin (n + 1)) ∈ S
    · rw [if_pos (Finset.mem_erase.2 ⟨hne, h⟩), if_pos h]
      omega
    · rw [if_neg (fun h' => h (Finset.mem_erase.1 h').2), if_neg h]
      omega
  · have ha0 : a = 0 := by
      apply Fin.ext
      have : a.val = 0 := by omega
      rw [this]
      simp
    subst ha0
    have hc : (S.erase 0).filter (fun j => 1 ≤ j.val) = S.filter (fun j => 1 ≤ j.val) := by
      rw [Finset.filter_erase]
      apply Finset.erase_eq_of_not_mem
      intro hm
      have := (Finset.mem_filter.1 hm).2
      simp at this
    rw [hc, if_neg (Finset.not_mem_erase _ _), if_pos ha]
    omega

/-! ### Classification of the simplices of level exactly `2m + 1` -/

theorem fine_classify (m : ℕ) (T : Finset (Fin (n + 2))) (h : fineLevel T = 2 * m + 1) :
    ∃ V : Finset (Fin n), V.card = m ∧ (T = t0 V ∨ T = t1 V ∨ T = t01 V) := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter (fun i => blkG n i ∈ T)
  have hfil : T.filter (fun j => 2 ≤ j.val) = V.image (blkG n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, V, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, h2⟩
      obtain ⟨i, rfl⟩ := exists_blkG h2
      exact ⟨i, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, by rw [blkG_val]; omega⟩
  have hex : ∃ j ∈ T, j.val < 2 := by
    by_contra hne
    unfold fineLevel at h
    rw [if_neg hne] at h
    omega
  have hVm : V.card = m := by
    have hcard : V.card = (T.filter (fun j => 2 ≤ j.val)).card := by
      rw [hfil, Finset.card_image_of_injective _ blkG_injective]
    unfold fineLevel at h
    rw [if_pos hex] at h
    omega
  refine ⟨V, hVm, ?_⟩
  have key : ∀ j : Fin (n + 2), 2 ≤ j.val → (j ∈ T ↔ j ∈ V.image (blkG n)) := by
    intro j hj
    rw [← hfil, Finset.mem_filter]
    exact ⟨fun h' => ⟨h', hj⟩, fun h' => h'.1⟩
  obtain ⟨j0, hj0, hj0lt⟩ := hex
  by_cases h0 : (0 : Fin (n + 2)) ∈ T
  · by_cases h1 : (1 : Fin (n + 2)) ∈ T
    · right; right
      ext j
      unfold t01
      simp only [Finset.mem_insert]
      constructor
      · intro hj
        by_cases hj2 : 2 ≤ j.val
        · right; right; exact (key j hj2).1 hj
        · rcases small_cases (show j.val < 2 by omega) with rfl | rfl
          · left; rfl
          · right; left; rfl
      · rintro (rfl | rfl | hj)
        · exact h0
        · exact h1
        · exact (key j (ge2_of_mem_img hj)).2 hj
    · left
      ext j
      unfold t0
      simp only [Finset.mem_insert]
      constructor
      · intro hj
        by_cases hj2 : 2 ≤ j.val
        · right; exact (key j hj2).1 hj
        · rcases small_cases (show j.val < 2 by omega) with rfl | rfl
          · left; rfl
          · exact absurd hj h1
      · rintro (rfl | hj)
        · exact h0
        · exact (key j (ge2_of_mem_img hj)).2 hj
  · by_cases h1 : (1 : Fin (n + 2)) ∈ T
    · right; left
      ext j
      unfold t1
      simp only [Finset.mem_insert]
      constructor
      · intro hj
        by_cases hj2 : 2 ≤ j.val
        · right; exact (key j hj2).1 hj
        · rcases small_cases (show j.val < 2 by omega) with rfl | rfl
          · exact absurd hj h0
          · left; rfl
      · rintro (rfl | hj)
        · exact h1
        · exact (key j (ge2_of_mem_img hj)).2 hj
    · exfalso
      rcases small_cases hj0lt with rfl | rfl
      · exact h0 hj0
      · exact h1 hj0

theorem coarse_classify (m : ℕ) (S : Finset (Fin (n + 1))) (h : coarseLevel S = 2 * m + 1) :
    ∃ V : Finset (Fin n), V.card = m ∧ S = sU V := by
  classical
  let V : Finset (Fin n) := Finset.univ.filter (fun i => i.succ ∈ S)
  have hfil : S.filter (fun j => 1 ≤ j.val) = V.image Fin.succ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, V, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, h2⟩
      obtain ⟨i, rfl⟩ := exists_succ' h2
      exact ⟨i, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, by rw [Fin.val_succ]; omega⟩
  have h0 : (0 : Fin (n + 1)) ∈ S := by
    by_contra hne
    unfold coarseLevel at h
    rw [if_neg hne] at h
    omega
  have hVm : V.card = m := by
    have hcard : V.card = (S.filter (fun j => 1 ≤ j.val)).card := by
      rw [hfil, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    unfold coarseLevel at h
    rw [if_pos h0] at h
    omega
  refine ⟨V, hVm, ?_⟩
  ext j
  unfold sU
  simp only [Finset.mem_insert]
  constructor
  · intro hj
    by_cases hj1 : 1 ≤ j.val
    · right
      rw [← hfil]
      exact Finset.mem_filter.2 ⟨hj, hj1⟩
    · left
      apply Fin.ext
      have : j.val = 0 := by omega
      rw [this]
      simp
  · rintro (rfl | hj)
    · exact h0
    · rw [← hfil] at hj
      exact (Finset.mem_filter.1 hj).1

/-! ### Injectivity -/

theorem t0_inj {V V' : Finset (Fin n)} (h : t0 V = t0 V') : V = V' := by
  have := congrArg (fun T => T.filter (fun j => 2 ≤ j.val)) h
  simp only [filter_t0] at this
  exact Finset.image_injective blkG_injective this

theorem t1_inj {V V' : Finset (Fin n)} (h : t1 V = t1 V') : V = V' := by
  have := congrArg (fun T => T.filter (fun j => 2 ≤ j.val)) h
  simp only [filter_t1] at this
  exact Finset.image_injective blkG_injective this

theorem t01_inj {V V' : Finset (Fin n)} (h : t01 V = t01 V') : V = V' := by
  have := congrArg (fun T => T.filter (fun j => 2 ≤ j.val)) h
  simp only [filter_t01] at this
  exact Finset.image_injective blkG_injective this

theorem sU_inj {V V' : Finset (Fin n)} (h : sU V = sU V') : V = V' := by
  have := congrArg (fun T => T.filter (fun j => 1 ≤ j.val)) h
  simp only [filter_sU] at this
  exact Finset.image_injective (Fin.succ_injective _) this

theorem t0_ne_t1 (V V' : Finset (Fin n)) : t0 V ≠ t1 V' := by
  intro h
  exact zero_not_mem_t1 V' (h ▸ Finset.mem_insert_self _ _)

theorem t1_ne_t0 (V V' : Finset (Fin n)) : t1 V ≠ t0 V' := fun h => t0_ne_t1 V' V h.symm

end Simplices

end ImplicitAtlas.PhaseOne
end
