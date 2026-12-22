import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep.Simplices

/-!
# Odd step: components of the total Čech differential

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122).  Component formulas for the total Čech
differential `cechD` at a simplex all of whose faces carry a vanishing component (then only the
internal differential survives), at a simplex `{0, 1} ∪ (V + 2)` of the fine cover (then exactly
the two faces `{0} ∪ (V + 2)` and `{1} ∪ (V + 2)` of the same level survive), and for the
refinement map along the monotone map `mergeFun n` (whose sign is `1`).
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem cast_column_apply {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (p : ℕ) {i j : ℤ}
    (e : i = j) (y : CechColumn C F p i) (S : {S : Finset (Fin N) // S.card = p + 1}) :
    (cast (congrArg (CechColumn C F p) e) y) S =
      cast (congrArg (fun k : ℤ => ((F.obj (C.overlap S.1)).X k : Type)) e) (y S) := by
  subst e
  rfl

/-- When all faces of a simplex carry a vanishing component, only the internal differential
survives in the component of the total differential. -/
theorem cechD_apply_of_faces {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (q : ℤ)
    (x : CechGraded C F q) (p : ℕ) (T : {T : Finset (Fin N) // T.card = p + 1})
    (hx : ∀ p' : ℕ, p = p' + 1 → ∀ S : {S : Finset (Fin N) // S.card = p' + 1},
      S.1 ⊆ T.1 → x p' S = 0) :
    cechD C F q x p T =
      ((-1 : ℚ) ^ p) • (F.obj (C.overlap T.1)).d (q - (p : ℤ)) (q + 1 - (p : ℤ)) (x p T) := by
  cases p with
  | zero =>
    rw [cechD_zero]
    simp
  | succ p =>
    rw [cechD_succ C F q x p]
    simp only [Pi.add_apply]
    have h1 : (cast (congrArg (CechColumn C F (p + 1))
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (x p))) T = 0 := by
      refine filStable_cast_column_apply_zero C F (p + 1)
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) _ T ?_
      rw [cechHorizontal_apply']
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hx p rfl ⟨T.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, T.2]; rfl⟩
        (Finset.erase_subset _ _), map_zero, smul_zero]
    rw [h1, zero_add]

/-- The component of the total differential in a column `p + 1`, with the explicit identification
of the internal degree of the horizontal part. -/
theorem cechD_succ_apply {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (q : ℤ)
    (x : CechGraded C F q) (p : ℕ) (T : {T : Finset (Fin N) // T.card = p + 1 + 1}) :
    cechD C F q x (p + 1) T =
      cast (congrArg (fun k : ℤ => ((F.obj (C.overlap T.1)).X k : Type))
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (x p) T) +
      ((-1 : ℚ) ^ (p + 1)) • (F.obj (C.overlap T.1)).d (q - ((p + 1 : ℕ) : ℤ))
        (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T) := by
  rw [cechD_succ C F q x p]
  simp only [Pi.add_apply]
  rw [cast_column_apply C F (p + 1) (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega)]

theorem faceRes_congr {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) {p : ℕ} {i : ℤ}
    (x : CechColumn C F p i) {S S' T : Finset (Fin N)} (h : S = S') (hST : S ⊆ T)
    (hS'T : S' ⊆ T) (hs : S.card = p + 1) (hs' : S'.card = p + 1) :
    (C.faceRes F S T hST).f i (x ⟨S, hs⟩) = (C.faceRes F S' T hS'T).f i (x ⟨S', hs'⟩) := by
  subst h
  rfl

theorem res_col_congr {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) {p : ℕ} {i : ℤ}
    (y : CechColumn C F p i) {R R' : Finset (Fin N)} (hR : R.card = p + 1)
    (hR' : R'.card = p + 1) (h : R = R') (K : KSet X) (h1 : K.1 ⊆ (C.overlap R).1)
    (h2 : K.1 ⊆ (C.overlap R').1) :
    (F.res (C.overlap R) K h1).f i (y ⟨R, hR⟩) = (F.res (C.overlap R') K h2).f i (y ⟨R', hR'⟩) := by
  subst h
  rfl

theorem t0_sub_t01 {n : ℕ} (V : Finset (Fin n)) : t0 V ⊆ t01 V := by
  intro j hj
  unfold t0 at hj
  unfold t01
  simp only [Finset.mem_insert] at hj ⊢
  tauto

theorem t1_sub_t01 {n : ℕ} (V : Finset (Fin n)) : t1 V ⊆ t01 V := by
  intro j hj
  unfold t1 at hj
  unfold t01
  simp only [Finset.mem_insert] at hj ⊢
  tauto

theorem t01_erase_zero {n : ℕ} (V : Finset (Fin n)) : (t01 V).erase 0 = t1 V := by
  unfold t01 t1
  apply Finset.erase_insert
  rw [Finset.mem_insert]
  rintro (h | h)
  · exact zero_ne_one2 h
  · exact zero_not_mem_img V h

theorem t01_erase_one {n : ℕ} (V : Finset (Fin n)) : (t01 V).erase 1 = t0 V := by
  unfold t01 t0
  rw [Finset.erase_insert_of_ne zero_ne_one2]
  rw [Finset.erase_insert (one_not_mem_img V)]

/-- The horizontal differential at the simplex `{0, 1} ∪ (V + 2)`: only the two faces of the
same level survive. -/
theorem horizontal_t01 {n : ℕ} (D : CompactCover X (n + 2)) (F : KPresheaf X) (m : ℕ) (i : ℤ)
    (x : CechColumn D F m i) (V : Finset (Fin n)) (hV : V.card = m)
    (hx : ∀ S : {S : Finset (Fin (n + 2)) // S.card = m + 1}, fineLevel S.1 < 2 * m + 1 →
      x S = 0) :
    cechHorizontal D F m i x ⟨t01 V, by rw [t01_card, hV]⟩ =
      (D.faceRes F (t1 V) (t01 V) (t1_sub_t01 V)).f i (x ⟨t1 V, by rw [t1_card, hV]⟩) -
      (D.faceRes F (t0 V) (t01 V) (t0_sub_t01 V)).f i (x ⟨t0 V, by rw [t0_card, hV]⟩) := by
  have hm0 : (0 : Fin (n + 2)) ∈ t01 V := Finset.mem_insert_self _ _
  have hm1 : (1 : Fin (n + 2)) ∈ t01 V := by
    unfold t01
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hne : (⟨0, hm0⟩ : ↥(t01 V)) ≠ ⟨1, hm1⟩ := fun h => zero_ne_one2 (congrArg Subtype.val h)
  rw [cechHorizontal_apply']
  rw [Finset.sum_eq_add (⟨0, hm0⟩ : ↥(t01 V)) ⟨1, hm1⟩ hne ?_ (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  · dsimp only
    have hf0 : ((t01 V).filter (fun b => b < (0 : Fin (n + 2)))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      exact Fin.not_lt_zero b
    have hf1 : ((t01 V).filter (fun b => b < (1 : Fin (n + 2)))).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hb⟩
        have hb' : b.val < (1 : Fin (n + 2)).val := hb
        rw [val_one2] at hb'
        exact Fin.ext (by rw [val_zero2]; omega)
      · rintro rfl
        refine ⟨hm0, ?_⟩
        show (0 : Fin (n + 2)).val < (1 : Fin (n + 2)).val
        rw [val_zero2, val_one2]
        omega
    rw [hf0, hf1, pow_zero, pow_one, one_smul, neg_smul, one_smul]
    rw [faceRes_congr D F x (t01_erase_zero V) (Finset.erase_subset _ _) (t1_sub_t01 V) _
      (by rw [t1_card, hV]), faceRes_congr D F x (t01_erase_one V) (Finset.erase_subset _ _)
      (t0_sub_t01 V) _ (by rw [t0_card, hV])]
    rw [sub_eq_add_neg]
  · rintro ⟨c, hc⟩ _ ⟨hc0, hc1⟩
    have hc2 : 2 ≤ c.val := by
      by_contra hlt
      rcases small_cases (show c.val < 2 by omega) with rfl | rfl
      · exact hc0 rfl
      · exact hc1 rfl
    have hlt : fineLevel ((t01 V).erase c) < 2 * m + 1 := by
      have := fineLevel_erase_lt_ge2 (t01 V) hc hc2
      rw [fineLevel_t01, hV] at this
      exact this
    dsimp only
    rw [hx ⟨(t01 V).erase c, by rw [Finset.card_erase_of_mem hc, t01_card, hV]; rfl⟩ hlt,
      map_zero, smul_zero]

/-- The refinement along `mergeFun n` carries sign `1`. -/
theorem refineSign_mergeFun {n : ℕ} (T : Finset (Fin (n + 2))) :
    refineSign (mergeFun n) T = 1 := by
  unfold refineSign
  have : (T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ mergeFun n ab.2 < mergeFun n ab.1) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    rintro ⟨a, b⟩ _ ⟨hab, hlt⟩
    have h1 := filStable_mergeFun_val a
    have h2 := filStable_mergeFun_val b
    have h3 : (mergeFun n b).val < (mergeFun n a).val := hlt
    have h4 : a.val < b.val := hab
    omega
  rw [this]
  simp

theorem refine_apply_pos {n : ℕ} (F : KPresheaf X) (D : CompactCover X (n + 2)) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (p : ℕ)
    (T : {T : Finset (Fin (n + 2)) // T.card = p + 1})
    (e : (T.1.image (mergeFun n)).card = p + 1) :
    (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q z p T =
      (F.res _ _ ((mergedCover D).refinement_subset D (mergeFun n) (mergedCover_refines D) T.1)).f
        (q - (p : ℤ)) ((z : CechGraded (mergedCover D) F q) p ⟨T.1.image (mergeFun n), e⟩) := by
  rw [cechRefine_apply, dif_pos e, refineSign_mergeFun, one_smul]

theorem refine_apply_neg {n : ℕ} (F : KPresheaf X) (D : CompactCover X (n + 2)) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (p : ℕ)
    (T : {T : Finset (Fin (n + 2)) // T.card = p + 1})
    (e : ¬ (T.1.image (mergeFun n)).card = p + 1) :
    (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q z p T = 0 := by
  rw [cechRefine_apply, dif_neg e]

/-! ### Filtration helpers -/

theorem mem_coarseFil_succ_of_level (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (q : ℤ) (u : (cechTotal (mergedCover D) F).X q) (hu : u ∈ coarseFil F D k q)
    (h : ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}), coarseLevel S.1 = k →
      (u : CechGraded (mergedCover D) F q) p S = 0) : u ∈ coarseFil F D (k + 1) q := by
  refine mem_coarseFil.2 (fun p S hS => ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hS with h' | h'
  · exact mem_coarseFil.1 hu p S h'
  · exact h p S h'

theorem mem_fineFil_succ_of_level (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (q : ℤ) (u : (cechTotal D F).X q) (hu : u ∈ fineFil F D k q)
    (h : ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}), fineLevel T.1 = k →
      (u : CechGraded D F q) p T = 0) : u ∈ fineFil F D (k + 1) q := by
  refine mem_fineFil.2 (fun p T hT => ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hT with h' | h'
  · exact mem_fineFil.1 hu p T h'
  · exact h p T h'

end ImplicitAtlas.PhaseOne
end
