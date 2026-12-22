import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.OddStep.Block

/-!
# The graded step of the filtered cone at an odd level

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122), inductive step (merging the first two pieces
of a finite compact cover), odd filtration level `k = 2m + 1`.  Let `(z, x)` be a cocycle of the
cone of the refinement `Tot Č(mergedCover D; F) → Tot Č(D; F)` supported at levels `≥ k`.  The
components of `z` (resp. `x`) of level exactly `k` live at the coarse simplices `{0} ∪ (V + 1)`
(resp. at the fine simplices `{0} ∪ (V + 2)`, `{1} ∪ (V + 2)`, `{0, 1} ∪ (V + 2)`) for the
`m`-element subsets `V` of `Fin n`.  Block by block the cocycle equations are the hypotheses of
the Mayer–Vietoris property `F.mvDescent` for the compact sets `K₀ ∩ K_V`, `K₁ ∩ K_V`,
`(K₀ ∪ K₁) ∩ K_V`, `K₀ ∩ K₁ ∩ K_V` (`odd_block`), and the solutions assemble to a primitive
`(y, w)` supported at level `k` (`oddStep_gen`), proving `gradedStep_odd`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A cochain with prescribed values on the images of an injective family of indices and zero
elsewhere. -/
theorem exists_single_sum {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    {β : J → Type*} [∀ j, AddCommGroup (β j)] (e : I → J) (he : Function.Injective e)
    (v : ∀ i, β (e i)) :
    ∃ c : ∀ j, β j, (∀ i, c (e i) = v i) ∧ ∀ j, (∀ i, j ≠ e i) → c j = 0 := by
  refine ⟨∑ i, Pi.single (e i) (v i), fun i₀ => ?_, fun j hj => ?_⟩
  · rw [Finset.sum_apply, Finset.sum_eq_single i₀]
    · exact Pi.single_eq_same _ _
    · intro i _ hne
      exact Pi.single_eq_of_ne (fun h => hne (he h).symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (hj i) _

theorem coarseLevel_sUe {n : ℕ} (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    coarseLevel (sUe m V).1 = 2 * m + 1 := by
  show coarseLevel (sU V.1) = _
  rw [coarseLevel_sU, V.2]

theorem fineLevel_t0e {n : ℕ} (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    fineLevel (t0e m V).1 = 2 * m + 1 := by
  show fineLevel (t0 V.1) = _
  rw [fineLevel_t0, V.2]

theorem fineLevel_t1e {n : ℕ} (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    fineLevel (t1e m V).1 = 2 * m + 1 := by
  show fineLevel (t1 V.1) = _
  rw [fineLevel_t1, V.2]

theorem fineLevel_t01e {n : ℕ} (m : ℕ) (V : {V : Finset (Fin n) // V.card = m}) :
    fineLevel (t01e m V).1 = 2 * m + 1 := by
  show fineLevel (t01 V.1) = _
  rw [fineLevel_t01, V.2]

/-- The graded step at the odd level `2m + 1`, in degrees `q, q + 1, q + 2`. -/
theorem oddStep_gen (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n + 2))
    (m : ℕ) (q0 q1 q2 : ℤ) (h01 : q0 + 1 = q1) (h12 : q1 + 1 = q2)
    (z : (cechTotal (mergedCover D) F).X q2) (x : (cechTotal D F).X q1)
    (hz : z ∈ coarseFil F D (2 * m + 1) q2) (hx : x ∈ fineFil F D (2 * m + 1) q1)
    (hdz : (cechTotal (mergedCover D) F).d q2 (q2 + 1) z = 0)
    (hdx : (cechTotal D F).d q1 q2 x =
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q2 z) :
    ∃ (y : (cechTotal (mergedCover D) F).X q1) (w : (cechTotal D F).X q0),
      (cechTotal (mergedCover D) F).d q1 q2 y - z ∈ coarseFil F D (2 * m + 1 + 1) q2 ∧
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q1 y +
        (cechTotal D F).d q0 q1 w - x ∈ fineFil F D (2 * m + 1 + 1) q1 := by
  subst h12
  subst h01
  have hz' : ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}),
      coarseLevel S.1 < 2 * m + 1 → (z : CechGraded (mergedCover D) F (q0 + 1 + 1)) p S = 0 :=
    fun p S hS => mem_coarseFil.1 hz p S hS
  have hx' : ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}),
      fineLevel T.1 < 2 * m + 1 → (x : CechGraded D F (q0 + 1)) p T = 0 :=
    fun p T hT => mem_fineFil.1 hx p T hT
  have hdz' : cechD (mergedCover D) F (q0 + 1 + 1) z = 0 :=
    (filStable_cechTotal_d_apply (mergedCover D) F (q0 + 1 + 1) z).symm.trans hdz
  have hdx' : cechD D F (q0 + 1) x =
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1 + 1) z :=
    (filStable_cechTotal_d_apply D F (q0 + 1) x).symm.trans hdx
  have B : ∀ V : {V : Finset (Fin n) // V.card = m}, OddBlock F D m q0 z x V :=
    fun V => (odd_block F h₂ D m q0 z x hz' hx' hdz' hdx' V).some
  -- the columns of the primitive
  obtain ⟨ycol, hy1, hy0⟩ := exists_single_sum
    (β := fun S : {S : Finset (Fin (n + 1)) // S.card = m + 1} =>
      ((F.obj ((mergedCover D).overlap S.1)).X (q0 + 1 - (m : ℤ)) : Type))
    (sUe m) (sUe_inj m) (fun V => (B V).Y)
  obtain ⟨wcol0, hw01, hw00⟩ := exists_single_sum
    (β := fun T : {T : Finset (Fin (n + 2)) // T.card = m + 1} =>
      ((F.obj (D.overlap T.1)).X (q0 - (m : ℤ)) : Type))
    (Sum.elim (t0e m) (t1e m))
    (by
      rintro (V | V) (V' | V') h
      · simp only [Sum.elim_inl] at h
        exact congrArg Sum.inl (t0e_inj m h)
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd h (t0e_ne_t1e m V V')
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd h (t1e_ne_t0e m V V')
      · simp only [Sum.elim_inr] at h
        exact congrArg Sum.inr (t1e_inj m h))
    (fun i => match i with
      | Sum.inl V => (B V).Wu
      | Sum.inr V => (B V).Wv)
  obtain ⟨wcol1, hw11, hw10⟩ := exists_single_sum
    (β := fun T : {T : Finset (Fin (n + 2)) // T.card = m + 1 + 1} =>
      ((F.obj (D.overlap T.1)).X (q0 - ((m + 1 : ℕ) : ℤ)) : Type))
    (t01e m) (t01e_inj m) (fun V => (B V).Ww)
  have hwu : ∀ V, wcol0 (t0e m V) = (B V).Wu := fun V => hw01 (Sum.inl V)
  have hwv : ∀ V, wcol0 (t1e m V) = (B V).Wv := fun V => hw01 (Sum.inr V)
  obtain ⟨y, hym, hyne⟩ : ∃ y : CechGraded (mergedCover D) F (q0 + 1),
      y m = ycol ∧ ∀ p, p ≠ m → y p = 0 :=
    ⟨Pi.single m ycol, Pi.single_eq_same _ _, fun p hp => Pi.single_eq_of_ne hp _⟩
  obtain ⟨w, hwm, hwm1, hwne⟩ : ∃ w : CechGraded D F q0,
      w m = wcol0 ∧ w (m + 1) = wcol1 ∧ ∀ p, p ≠ m → p ≠ m + 1 → w p = 0 :=
    ⟨Pi.single m wcol0 + Pi.single (m + 1) wcol1,
      by rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by omega), add_zero],
      by rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by omega), zero_add],
      fun p hp hp' => by
        rw [Pi.add_apply, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hp', add_zero]⟩
  have hwu' : ∀ V, w m (t0e m V) = (B V).Wu := fun V => by rw [hwm]; exact hwu V
  have hwv' : ∀ V, w m (t1e m V) = (B V).Wv := fun V => by rw [hwm]; exact hwv V
  have hww' : ∀ V, w (m + 1) (t01e m V) = (B V).Ww := fun V => by rw [hwm1]; exact hw11 V
  have hy1' : ∀ V, y m (sUe m V) = (B V).Y := fun V => by rw [hym]; exact hy1 V
  -- vanishing below level `2m + 1`
  have hy_van : ∀ (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}),
      coarseLevel S.1 < 2 * m + 1 → y p S = 0 := by
    intro p S hS
    by_cases hp : p = m
    · subst hp
      rw [hym]
      apply hy0
      intro V h
      rw [h, coarseLevel_sUe] at hS
      exact lt_irrefl _ hS
    · rw [hyne p hp]
      rfl
  have hw_van : ∀ (p : ℕ) (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}),
      fineLevel T.1 < 2 * m + 1 → w p T = 0 := by
    intro p T hT
    by_cases hp : p = m
    · subst hp
      rw [hwm]
      apply hw00
      rintro (V | V) h
      · simp only [Sum.elim_inl] at h
        rw [h, fineLevel_t0e] at hT
        exact lt_irrefl _ hT
      · simp only [Sum.elim_inr] at h
        rw [h, fineLevel_t1e] at hT
        exact lt_irrefl _ hT
    · by_cases hp' : p = m + 1
      · subst hp'
        rw [hwm1]
        apply hw10
        intro V h
        rw [h, fineLevel_t01e] at hT
        exact lt_irrefl _ hT
      · rw [hwne p hp hp']
        rfl
  have hy_mem : (y : (cechTotal (mergedCover D) F).X (q0 + 1)) ∈ coarseFil F D (2 * m + 1) (q0 + 1) :=
    mem_coarseFil.2 hy_van
  have hw_mem : (w : (cechTotal D F).X q0) ∈ fineFil F D (2 * m + 1) q0 :=
    mem_fineFil.2 hw_van
  refine ⟨y, w, ?_, ?_⟩
  · -- the coarse equation
    refine mem_coarseFil_succ_of_level F D (2 * m + 1) _ _
      (sub_mem (cechD_mem_coarseFil F D _ _ y hy_mem) hz) ?_
    intro p S hS
    obtain ⟨V, hV, hSV⟩ := coarse_classify m S.1 hS
    obtain ⟨S, hS0⟩ := S
    dsimp only at hSV
    subst hSV
    have hp : m = p := by
      rw [sU_card, hV] at hS0
      omega
    let Vs : {V : Finset (Fin n) // V.card = m} := ⟨V, hV⟩
    subst hp
    rw [filStable_cechTotal_d_apply]
    have hfaces : ∀ p' : ℕ, m = p' + 1 → ∀ S' : {S : Finset (Fin (n + 1)) // S.card = p' + 1},
        S'.1 ⊆ (sUe m Vs).1 → y p' S' = 0 := by
      intro p' hp' S' hS'
      apply hy_van
      have hc : S'.1.card < (sU V).card := by
        rw [S'.2, sU_card, hV]
        omega
      have := coarse_sub_lt (S := sU V) hS' hc
      rw [coarseLevel_sU, hV] at this
      exact this
    show cechD (mergedCover D) F (q0 + 1) y m (sUe m Vs) - z m (sUe m Vs) = 0
    rw [cechD_apply_of_faces (mergedCover D) F (q0 + 1) y m (sUe m Vs) hfaces, hy1' Vs]
    exact sub_eq_zero.2 (B Vs).K1
  · -- the fine equation
    refine mem_fineFil_succ_of_level F D (2 * m + 1) _ _
      (sub_mem (add_mem (refine_mem_fineFil F D _ _ y hy_mem) (cechD_mem_fineFil F D _ _ w hw_mem))
        hx) ?_
    intro p T hT
    obtain ⟨V, hV, hTV⟩ := fine_classify m T.1 hT
    obtain ⟨T, hT0⟩ := T
    dsimp only at hTV
    let Vs : {V : Finset (Fin n) // V.card = m} := ⟨V, hV⟩
    rw [filStable_cechTotal_d_apply]
    rcases hTV with rfl | rfl | rfl
    · -- the simplex `t0 V`
      have hp : m = p := by
        rw [t0_card, hV] at hT0
        omega
      subst hp
      have hfaces : ∀ p' : ℕ, m = p' + 1 → ∀ S' : {S : Finset (Fin (n + 2)) // S.card = p' + 1},
          S'.1 ⊆ (t0e m Vs).1 → w p' S' = 0 := by
        intro p' hp' S' hS'
        apply hw_van
        have hc : S'.1.card < (t0 V).card := by
          rw [S'.2, t0_card, hV]
          omega
        have := fine_sub_lt_t0 V (S' := S'.1) hS' hc
        rw [fineLevel_t0, hV] at this
        exact this
      have hφ := refine_apply_pos F D (q0 + 1) y m (t0e m Vs) (by
        show ((t0 V).image (mergeFun n)).card = m + 1
        rw [t0_image, sU_card, hV])
      rw [hym] at hφ
      have hφ' := res_col_congr (mergedCover D) F ycol (R := (t0 V).image (mergeFun n))
        (R' := sU V) (by rw [t0_image, sU_card, hV]) (by rw [sU_card, hV]) (t0_image V)
        (D.overlap (t0 V)) ((mergedCover D).refinement_subset D (mergeFun n)
          (mergedCover_refines D) (t0 V)) (ov_sub0 D V)
      have hA : (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1) y
          m (t0e m Vs) =
          (F.res ((mergedCover D).overlap (sU V)) (D.overlap (t0 V)) (ov_sub0 D V)).f
            (q0 + 1 - (m : ℤ)) (B Vs).Y := by
        refine hφ.trans (hφ'.trans ?_)
        rw [← hy1 Vs]
        try rfl
      have hD := cechD_apply_of_faces D F q0 w m (t0e m Vs) hfaces
      rw [hwu' Vs] at hD
      show (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1) y m
          (t0e m Vs) + cechD D F q0 w m (t0e m Vs) - (x : CechGraded D F (q0 + 1)) m (t0e m Vs) = 0
      rw [hA, hD]
      exact sub_eq_zero.2 (B Vs).K2
    · -- the simplex `t1 V`
      have hp : m = p := by
        rw [t1_card, hV] at hT0
        omega
      subst hp
      have hfaces : ∀ p' : ℕ, m = p' + 1 → ∀ S' : {S : Finset (Fin (n + 2)) // S.card = p' + 1},
          S'.1 ⊆ (t1e m Vs).1 → w p' S' = 0 := by
        intro p' hp' S' hS'
        apply hw_van
        have hc : S'.1.card < (t1 V).card := by
          rw [S'.2, t1_card, hV]
          omega
        have := fine_sub_lt_t1 V (S' := S'.1) hS' hc
        rw [fineLevel_t1, hV] at this
        exact this
      have hφ := refine_apply_pos F D (q0 + 1) y m (t1e m Vs) (by
        show ((t1 V).image (mergeFun n)).card = m + 1
        rw [t1_image, sU_card, hV])
      rw [hym] at hφ
      have hφ' := res_col_congr (mergedCover D) F ycol (R := (t1 V).image (mergeFun n))
        (R' := sU V) (by rw [t1_image, sU_card, hV]) (by rw [sU_card, hV]) (t1_image V)
        (D.overlap (t1 V)) ((mergedCover D).refinement_subset D (mergeFun n)
          (mergedCover_refines D) (t1 V)) (ov_sub1 D V)
      have hA : (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1) y
          m (t1e m Vs) =
          (F.res ((mergedCover D).overlap (sU V)) (D.overlap (t1 V)) (ov_sub1 D V)).f
            (q0 + 1 - (m : ℤ)) (B Vs).Y := by
        refine hφ.trans (hφ'.trans ?_)
        rw [← hy1 Vs]
        try rfl
      have hD := cechD_apply_of_faces D F q0 w m (t1e m Vs) hfaces
      rw [hwv' Vs] at hD
      show (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1) y m
          (t1e m Vs) + cechD D F q0 w m (t1e m Vs) - (x : CechGraded D F (q0 + 1)) m (t1e m Vs) = 0
      rw [hA, hD]
      exact sub_eq_zero.2 (B Vs).K3
    · -- the simplex `t01 V`
      have hp : m + 1 = p := by
        rw [t01_card, hV] at hT0
        omega
      subst hp
      have hφ0 := refine_apply_neg F D (q0 + 1) y (m + 1) (t01e m Vs) (by
        show ¬ ((t01 V).image (mergeFun n)).card = m + 1 + 1
        rw [t01_image, sU_card, hV]
        omega)
      have hsucc := cechD_succ_apply D F q0 w m (t01e m Vs)
      have hh := horizontal_t01 D F m (q0 - (m : ℤ)) (w m) V hV (fun S hS => hw_van m S hS)
      have e1 : w m ⟨t1 V, by rw [t1_card, hV]⟩ = (B Vs).Wv := hwv' Vs
      have e0 : w m ⟨t0 V, by rw [t0_card, hV]⟩ = (B Vs).Wu := hwu' Vs
      rw [e1, e0] at hh
      have hh' : cechHorizontal D F m (q0 - (m : ℤ)) (w m) (t01e m Vs) =
          (F.res (D.overlap (t1 V)) (D.overlap (t01 V)) (ov_sub01_1 D V)).f (q0 - (m : ℤ))
            (B Vs).Wv -
          (F.res (D.overlap (t0 V)) (D.overlap (t01 V)) (ov_sub01_0 D V)).f (q0 - (m : ℤ))
            (B Vs).Wu := hh
      rw [hh'] at hsucc
      show (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f (q0 + 1) y
          (m + 1) (t01e m Vs) + cechD D F q0 w (m + 1) (t01e m Vs) -
          (x : CechGraded D F (q0 + 1)) (m + 1) (t01e m Vs) = 0
      rw [hφ0, hsucc, zero_add, hww' Vs]
      exact sub_eq_zero.2 (B Vs).K4

/-- The graded step of the filtered cone of the refinement map at an odd filtration level. -/
theorem gradedStep_odd (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n + 2))
    (k : ℕ) (hk : Odd k) : GradedStep F D k := by
  obtain ⟨m, rfl⟩ := hk
  intro a z x hz hx hdz hdx
  exact oddStep_gen F h₂ D m (a - 1) a (a + 1) (by omega) rfl z x hz hx hdz hdx

end ImplicitAtlas.PhaseOne
end
