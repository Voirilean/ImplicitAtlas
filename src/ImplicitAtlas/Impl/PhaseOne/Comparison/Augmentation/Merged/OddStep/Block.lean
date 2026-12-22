import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep.Simplices
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep.Component
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep.MV

/-!
# Odd step: the data of one block

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122).  For a cocycle `(z, x)` of the cone
supported at levels `≥ 2m + 1`, each block `V` (a `m`-element subset of `Fin n`) gives a
Mayer–Vietoris problem for the three fine simplices `t0 V`, `t1 V`, `t01 V` lying over the coarse
simplex `sU V`; `odd_block` solves it by `F.mvDescent` (`mv_block`).  The solution is packaged
as the structure `OddBlock`, whose equations are exactly the conditions making the primitive
`(y, w)` supported at the level `2m + 1` correct the cocycle on the block.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

section Blocks

variable {n : ℕ}

/-- The coarse simplex of a block, as an element of the column `m`. -/
def sUe (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    {S : Finset (Fin (n + 1)) // S.card = m + 1} := ⟨sU V.1, by rw [sU_card, V.2]⟩

/-- The fine simplex `t0 V` of a block, as an element of the column `m`. -/
def t0e (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    {T : Finset (Fin (n + 2)) // T.card = m + 1} := ⟨t0 V.1, by rw [t0_card, V.2]⟩

/-- The fine simplex `t1 V` of a block, as an element of the column `m`. -/
def t1e (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    {T : Finset (Fin (n + 2)) // T.card = m + 1} := ⟨t1 V.1, by rw [t1_card, V.2]⟩

/-- The fine simplex `t01 V` of a block, as an element of the column `m + 1`. -/
def t01e (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    {T : Finset (Fin (n + 2)) // T.card = m + 1 + 1} := ⟨t01 V.1, by rw [t01_card, V.2]⟩

theorem sUe_inj (m : ℕ) : Function.Injective (sUe (n := n) m) :=
  fun _ _ h => Subtype.ext (sU_inj (congrArg Subtype.val h))

theorem t0e_inj (m : ℕ) : Function.Injective (t0e (n := n) m) :=
  fun _ _ h => Subtype.ext (t0_inj (congrArg Subtype.val h))

theorem t1e_inj (m : ℕ) : Function.Injective (t1e (n := n) m) :=
  fun _ _ h => Subtype.ext (t1_inj (congrArg Subtype.val h))

theorem t01e_inj (m : ℕ) : Function.Injective (t01e (n := n) m) :=
  fun _ _ h => Subtype.ext (t01_inj (congrArg Subtype.val h))

theorem t0e_ne_t1e (m : ℕ) (V V' : {V : Finset (Fin n) // V.card = m}) : t0e m V ≠ t1e m V' :=
  fun h => t0_ne_t1 V.1 V'.1 (congrArg Subtype.val h)

theorem t1e_ne_t0e (m : ℕ) (V V' : {V : Finset (Fin n) // V.card = m}) : t1e m V ≠ t0e m V' :=
  fun h => t0e_ne_t1e m V' V h.symm

/-! ### Levels of sub-simplices -/

theorem exists_extra {α : Type*} [DecidableEq α] {S S' : Finset α} (h : S' ⊆ S)
    (hc : S'.card < S.card) : ∃ a ∈ S, a ∉ S' :=
  Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => by
    rw [e] at hc
    exact lt_irrefl _ hc⟩)

theorem coarse_sub_lt {S S' : Finset (Fin (n + 1))} (h : S' ⊆ S) (hc : S'.card < S.card) :
    coarseLevel S' < coarseLevel S := by
  obtain ⟨a, haS, haS'⟩ := exists_extra h hc
  have hsub : S' ⊆ S.erase a :=
    fun j hj => Finset.mem_erase.2 ⟨fun h' => haS' (h' ▸ hj), h hj⟩
  exact lt_of_le_of_lt (filStable_coarseLevel_mono hsub) (coarseLevel_erase_lt haS)

theorem fineLevel_erase_t0_lt (V : Finset (Fin n)) {a : Fin (n + 2)} (ha : a ∈ t0 V) :
    fineLevel ((t0 V).erase a) < fineLevel (t0 V) := by
  by_cases h2 : 2 ≤ a.val
  · exact fineLevel_erase_lt_ge2 _ ha h2
  · have ha0 : a = 0 := by
      rcases small_cases (show a.val < 2 by omega) with h | h
      · exact h
      · exact absurd (h ▸ ha) (one_not_mem_t0 V)
    subst ha0
    refine fineLevel_erase_lt_only _ ha (by rw [val_zero2]; omega) ?_
    intro j hj hj2
    unfold t0 at hj
    rcases Finset.mem_insert.1 hj with h | h
    · exact h
    · exact absurd (ge2_of_mem_img h) (by omega)

theorem fineLevel_erase_t1_lt (V : Finset (Fin n)) {a : Fin (n + 2)} (ha : a ∈ t1 V) :
    fineLevel ((t1 V).erase a) < fineLevel (t1 V) := by
  by_cases h2 : 2 ≤ a.val
  · exact fineLevel_erase_lt_ge2 _ ha h2
  · have ha0 : a = 1 := by
      rcases small_cases (show a.val < 2 by omega) with h | h
      · exact absurd (h ▸ ha) (zero_not_mem_t1 V)
      · exact h
    subst ha0
    refine fineLevel_erase_lt_only _ ha (by rw [val_one2]; omega) ?_
    intro j hj hj2
    unfold t1 at hj
    rcases Finset.mem_insert.1 hj with h | h
    · exact h
    · exact absurd (ge2_of_mem_img h) (by omega)

theorem fine_sub_lt_t0 (V : Finset (Fin n)) {S' : Finset (Fin (n + 2))} (h : S' ⊆ t0 V)
    (hc : S'.card < (t0 V).card) : fineLevel S' < fineLevel (t0 V) := by
  obtain ⟨a, haS, haS'⟩ := exists_extra h hc
  have hsub : S' ⊆ (t0 V).erase a :=
    fun j hj => Finset.mem_erase.2 ⟨fun h' => haS' (h' ▸ hj), h hj⟩
  exact lt_of_le_of_lt (filStable_fineLevel_mono hsub) (fineLevel_erase_t0_lt V haS)

theorem fine_sub_lt_t1 (V : Finset (Fin n)) {S' : Finset (Fin (n + 2))} (h : S' ⊆ t1 V)
    (hc : S'.card < (t1 V).card) : fineLevel S' < fineLevel (t1 V) := by
  obtain ⟨a, haS, haS'⟩ := exists_extra h hc
  have hsub : S' ⊆ (t1 V).erase a :=
    fun j hj => Finset.mem_erase.2 ⟨fun h' => haS' (h' ▸ hj), h hj⟩
  exact lt_of_le_of_lt (filStable_fineLevel_mono hsub) (fineLevel_erase_t1_lt V haS)

/-! ### The overlaps of a block -/

theorem ov_union (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    ((mergedCover D).overlap (sU V)).1 = (D.overlap (t0 V)).1 ∪ (D.overlap (t1 V)).1 := by
  ext y
  constructor
  · intro hy
    have h0 : y ∈ ((mergedCover D).piece 0).1 := hy 0 (Finset.mem_insert_self _ _)
    rw [mergedCover_piece_zero] at h0
    have hrest : ∀ i ∈ V, y ∈ (D.piece (blkG n i)).1 := fun i hi => by
      have := hy i.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
      rw [mergedCover_piece_succ] at this
      exact this
    rcases h0 with h0 | h0
    · left
      intro j hj
      unfold t0 at hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h0
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        exact hrest i hi
    · right
      intro j hj
      unfold t1 at hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h0
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        exact hrest i hi
  · intro hy i hi
    unfold sU at hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mergedCover_piece_zero]
      rcases hy with hy | hy
      · exact Or.inl (hy 0 (Finset.mem_insert_self _ _))
      · exact Or.inr (hy 1 (Finset.mem_insert_self _ _))
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      rw [mergedCover_piece_succ]
      rcases hy with hy | hy
      · exact hy (blkG n k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
      · exact hy (blkG n k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))

theorem ov_inter (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    (D.overlap (t01 V)).1 = (D.overlap (t0 V)).1 ∩ (D.overlap (t1 V)).1 := by
  ext y
  constructor
  · intro hy
    exact ⟨fun j hj => hy j (t0_sub_t01 V hj), fun j hj => hy j (t1_sub_t01 V hj)⟩
  · rintro ⟨h0, h1⟩ j hj
    unfold t01 at hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h0 _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h1 _ (Finset.mem_insert_self _ _)
      · exact h0 j (Finset.mem_insert_of_mem hj)

theorem ov_sub0 (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    (D.overlap (t0 V)).1 ⊆ ((mergedCover D).overlap (sU V)).1 := by
  rw [ov_union]
  exact Set.subset_union_left

theorem ov_sub1 (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    (D.overlap (t1 V)).1 ⊆ ((mergedCover D).overlap (sU V)).1 := by
  rw [ov_union]
  exact Set.subset_union_right

theorem ov_sub01_0 (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    (D.overlap (t01 V)).1 ⊆ (D.overlap (t0 V)).1 := by
  rw [ov_inter]
  exact Set.inter_subset_left

theorem ov_sub01_1 (D : CompactCover X (n + 2)) (V : Finset (Fin n)) :
    (D.overlap (t01 V)).1 ⊆ (D.overlap (t1 V)).1 := by
  rw [ov_inter]
  exact Set.inter_subset_right

end Blocks

/-- The solution of the Mayer–Vietoris problem of the block `V` for the cocycle `(z, x)` of the
cone.  The equations are those of the components of `d y - z`, `φ y + d w - x` at the simplices
`sU V`, `t0 V`, `t1 V`, `t01 V` for `y = Y` at `sU V` and `w = Wu, Wv, Ww` at `t0 V, t1 V,
t01 V`. -/
structure OddBlock (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (m : ℕ) (q : ℤ)
    (z : CechGraded (mergedCover D) F (q + 1 + 1)) (x : CechGraded D F (q + 1))
    (V : {V : Finset (Fin n) // V.card = m}) where
  Y : (F.obj ((mergedCover D).overlap (sU V.1))).X (q + 1 - (m : ℤ))
  Wu : (F.obj (D.overlap (t0 V.1))).X (q - (m : ℤ))
  Wv : (F.obj (D.overlap (t1 V.1))).X (q - (m : ℤ))
  Ww : (F.obj (D.overlap (t01 V.1))).X (q - ((m + 1 : ℕ) : ℤ))
  K1 : ((-1 : ℚ) ^ m) • (F.obj ((mergedCover D).overlap (sU V.1))).d (q + 1 - (m : ℤ))
      (q + 1 + 1 - (m : ℤ)) Y = z m (sUe m V)
  K2 : (F.res ((mergedCover D).overlap (sU V.1)) (D.overlap (t0 V.1)) (ov_sub0 D V.1)).f
      (q + 1 - (m : ℤ)) Y + ((-1 : ℚ) ^ m) • (F.obj (D.overlap (t0 V.1))).d (q - (m : ℤ))
      (q + 1 - (m : ℤ)) Wu = x m (t0e m V)
  K3 : (F.res ((mergedCover D).overlap (sU V.1)) (D.overlap (t1 V.1)) (ov_sub1 D V.1)).f
      (q + 1 - (m : ℤ)) Y + ((-1 : ℚ) ^ m) • (F.obj (D.overlap (t1 V.1))).d (q - (m : ℤ))
      (q + 1 - (m : ℤ)) Wv = x m (t1e m V)
  K4 : cast (congrArg (fun k : ℤ => ((F.obj (D.overlap (t01 V.1))).X k : Type))
        (show q - (m : ℤ) = q + 1 - ((m + 1 : ℕ) : ℤ) by omega))
      ((F.res (D.overlap (t1 V.1)) (D.overlap (t01 V.1)) (ov_sub01_1 D V.1)).f (q - (m : ℤ)) Wv -
        (F.res (D.overlap (t0 V.1)) (D.overlap (t01 V.1)) (ov_sub01_0 D V.1)).f (q - (m : ℤ)) Wu) +
      ((-1 : ℚ) ^ (m + 1)) • (F.obj (D.overlap (t01 V.1))).d (q - ((m + 1 : ℕ) : ℤ))
        (q + 1 - ((m + 1 : ℕ) : ℤ)) Ww = x (m + 1) (t01e m V)

theorem odd_block (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n + 2))
    (m : ℕ) (q : ℤ)
    (z : CechGraded (mergedCover D) F (q + 1 + 1)) (x : CechGraded D F (q + 1))
    (hz : ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}),
      coarseLevel S.1 < 2 * m + 1 → z p S = 0)
    (hx : ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}),
      fineLevel T.1 < 2 * m + 1 → x p T = 0)
    (hdz : cechD (mergedCover D) F (q + 1 + 1) z = 0)
    (hdx : cechD D F (q + 1) x =
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q + 1 + 1) z)
    (V : {V : Finset (Fin n) // V.card = m}) : Nonempty (OddBlock F D m q z x V) := by
  have hV := V.2
  have hfz : ∀ p' : ℕ, m = p' + 1 → ∀ S : {S : Finset (Fin (n + 1)) // S.card = p' + 1},
      S.1 ⊆ (sUe m V).1 → z p' S = 0 := by
    intro p' hp' S hS
    apply hz
    have hc : S.1.card < (sU V.1).card := by
      rw [S.2, sU_card, V.2]
      omega
    have := coarse_sub_lt (S := sU V.1) hS hc
    rw [coarseLevel_sU, V.2] at this
    exact this
  have hfx0 : ∀ p' : ℕ, m = p' + 1 → ∀ S : {S : Finset (Fin (n + 2)) // S.card = p' + 1},
      S.1 ⊆ (t0e m V).1 → x p' S = 0 := by
    intro p' hp' S hS
    apply hx
    have hc : S.1.card < (t0 V.1).card := by
      rw [S.2, t0_card, V.2]
      omega
    have := fine_sub_lt_t0 V.1 (S' := S.1) hS hc
    rw [fineLevel_t0, V.2] at this
    exact this
  have hfx1 : ∀ p' : ℕ, m = p' + 1 → ∀ S : {S : Finset (Fin (n + 2)) // S.card = p' + 1},
      S.1 ⊆ (t1e m V).1 → x p' S = 0 := by
    intro p' hp' S hS
    apply hx
    have hc : S.1.card < (t1 V.1).card := by
      rw [S.2, t1_card, V.2]
      omega
    have := fine_sub_lt_t1 V.1 (S' := S.1) hS hc
    rw [fineLevel_t1, V.2] at this
    exact this
  have hx' : ∀ S : {S : Finset (Fin (n + 2)) // S.card = m + 1}, fineLevel S.1 < 2 * m + 1 →
      x m S = 0 := fun S hS => hx m S hS
  have hres0 := res_col_congr (mergedCover D) F (z m) (R := (t0 V.1).image (mergeFun n))
    (R' := sU V.1) (by rw [t0_image, sU_card, V.2]) (by rw [sU_card, V.2]) (t0_image V.1)
    (D.overlap (t0 V.1)) ((mergedCover D).refinement_subset D (mergeFun n)
      (mergedCover_refines D) (t0 V.1)) (ov_sub0 D V.1)
  have hres1 := res_col_congr (mergedCover D) F (z m) (R := (t1 V.1).image (mergeFun n))
    (R' := sU V.1) (by rw [t1_image, sU_card, V.2]) (by rw [sU_card, V.2]) (t1_image V.1)
    (D.overlap (t1 V.1)) ((mergedCover D).refinement_subset D (mergeFun n)
      (mergedCover_refines D) (t1 V.1)) (ov_sub1 D V.1)
  have H1 : ((-1 : ℚ) ^ m) • (F.obj ((mergedCover D).overlap (sU V.1))).d
      (q + 1 + 1 - (m : ℤ)) (q + 1 + 1 + 1 - (m : ℤ)) (z m (sUe m V)) = 0 := by
    have e1 := cechD_apply_of_faces (mergedCover D) F (q + 1 + 1) z m (sUe m V) hfz
    rw [hdz] at e1
    exact e1.symm
  have H2 : ((-1 : ℚ) ^ m) • (F.obj (D.overlap (t0 V.1))).d (q + 1 - (m : ℤ))
      (q + 1 + 1 - (m : ℤ)) (x m (t0e m V)) =
      (F.res ((mergedCover D).overlap (sU V.1)) (D.overlap (t0 V.1)) (ov_sub0 D V.1)).f
        (q + 1 + 1 - (m : ℤ)) (z m (sUe m V)) := by
    have e1 := cechD_apply_of_faces D F (q + 1) x m (t0e m V) hfx0
    have e2 := congrArg (fun u : CechGraded D F (q + 1 + 1) => u m (t0e m V)) hdx
    simp only at e2
    rw [refine_apply_pos F D (q + 1 + 1) z m (t0e m V) (by
      show ((t0 V.1).image (mergeFun n)).card = m + 1
      rw [t0_image, sU_card, V.2])] at e2
    exact (e1.symm.trans e2).trans hres0
  have H3 : ((-1 : ℚ) ^ m) • (F.obj (D.overlap (t1 V.1))).d (q + 1 - (m : ℤ))
      (q + 1 + 1 - (m : ℤ)) (x m (t1e m V)) =
      (F.res ((mergedCover D).overlap (sU V.1)) (D.overlap (t1 V.1)) (ov_sub1 D V.1)).f
        (q + 1 + 1 - (m : ℤ)) (z m (sUe m V)) := by
    have e1 := cechD_apply_of_faces D F (q + 1) x m (t1e m V) hfx1
    have e2 := congrArg (fun u : CechGraded D F (q + 1 + 1) => u m (t1e m V)) hdx
    simp only at e2
    rw [refine_apply_pos F D (q + 1 + 1) z m (t1e m V) (by
      show ((t1 V.1).image (mergeFun n)).card = m + 1
      rw [t1_image, sU_card, V.2])] at e2
    exact (e1.symm.trans e2).trans hres1
  have H4 : cast (congrArg (fun k : ℤ => ((F.obj (D.overlap (t01 V.1))).X k : Type))
        (show q + 1 - (m : ℤ) = q + 1 + 1 - ((m + 1 : ℕ) : ℤ) by omega))
      ((F.res (D.overlap (t1 V.1)) (D.overlap (t01 V.1)) (ov_sub01_1 D V.1)).f
        (q + 1 - (m : ℤ)) (x m (t1e m V)) -
        (F.res (D.overlap (t0 V.1)) (D.overlap (t01 V.1)) (ov_sub01_0 D V.1)).f
        (q + 1 - (m : ℤ)) (x m (t0e m V))) +
      ((-1 : ℚ) ^ (m + 1)) • (F.obj (D.overlap (t01 V.1))).d (q + 1 - ((m + 1 : ℕ) : ℤ))
        (q + 1 + 1 - ((m + 1 : ℕ) : ℤ)) (x (m + 1) (t01e m V)) = 0 := by
    have e1 := cechD_succ_apply D F (q + 1) x m (t01e m V)
    have hh : cechHorizontal D F m (q + 1 - (m : ℤ)) (x m) (t01e m V) =
        (D.faceRes F (t1 V.1) (t01 V.1) (t1_sub_t01 V.1)).f (q + 1 - (m : ℤ)) (x m (t1e m V)) -
        (D.faceRes F (t0 V.1) (t01 V.1) (t0_sub_t01 V.1)).f (q + 1 - (m : ℤ)) (x m (t0e m V)) :=
      horizontal_t01 D F m (q + 1 - (m : ℤ)) (x m) V.1 V.2 hx'
    rw [hh] at e1
    have e2 := congrArg (fun u : CechGraded D F (q + 1 + 1) => u (m + 1) (t01e m V)) hdx
    simp only at e2
    rw [refine_apply_neg F D (q + 1 + 1) z (m + 1) (t01e m V) (by
      show ¬ ((t01 V.1).image (mergeFun n)).card = m + 1 + 1
      rw [t01_image, sU_card, V.2]
      omega)] at e2
    exact e1.symm.trans e2
  obtain ⟨Y, Wu, Wv, Ww, K1, K2, K3, K4⟩ := mv_block F h₂ (D.overlap (t0 V.1))
    (D.overlap (t1 V.1)) ((mergedCover D).overlap (sU V.1)) (D.overlap (t01 V.1))
    (ov_union D V.1) (ov_inter D V.1) (ov_sub0 D V.1) (ov_sub1 D V.1) (ov_sub01_0 D V.1)
    (ov_sub01_1 D V.1)
    (q + 1 + 1 - (m : ℤ)) (q + 1 + 1 + 1 - (m : ℤ)) (q + 1 - (m : ℤ))
    (q + 1 + 1 - ((m + 1 : ℕ) : ℤ)) (q - (m : ℤ)) (q + 1 - ((m + 1 : ℕ) : ℤ))
    (q - ((m + 1 : ℕ) : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((-1 : ℚ) ^ m) ((-1 : ℚ) ^ (m + 1)) (by rw [← mul_pow]; norm_num)
    (by rw [pow_succ]; ring)
    (z m (sUe m V)) (x m (t0e m V)) (x m (t1e m V)) (x (m + 1) (t01e m V)) H1 H2 H3 H4
  exact ⟨⟨Y, Wu, Wv, Ww, K1, K2, K3, K4⟩⟩

end ImplicitAtlas.PhaseOne
end
