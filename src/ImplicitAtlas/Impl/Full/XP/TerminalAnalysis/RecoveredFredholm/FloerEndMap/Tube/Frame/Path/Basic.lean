import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps

noncomputable section
open scoped ContDiff
open Matrix
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

private def PositiveMatrixPath {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  ∃ P : ℝ → Matrix ι ι ℝ,
    (∀ i j, ContDiff ℝ ∞ (fun t => P t i j)) ∧
    (∀ t ≤ 0, P t = 1) ∧ (∀ t ≥ 1, P t = A) ∧
    (∀ t, 0 < (P t).det)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem matPath_one : PositiveMatrixPath (1 : Matrix ι ι ℝ) := by
  refine ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => ?_⟩
  simp

private theorem matPath_mul {A B : Matrix ι ι ℝ}
    (hA : PositiveMatrixPath A) (hB : PositiveMatrixPath B) :
    PositiveMatrixPath (A * B) := by
  obtain ⟨P,hP,hP0,hP1,hPd⟩ := hA
  obtain ⟨Q,hQ,hQ0,hQ1,hQd⟩ := hB
  refine ⟨fun t => P t * Q t, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum (fun k _ => (hP i k).mul (hQ k j))
  · intro t ht
    change P t * Q t = 1
    rw [hP0 t ht, hQ0 t ht, one_mul]
  · intro t ht
    change P t * Q t = A * B
    rw [hP1 t ht, hQ1 t ht]
  · intro t
    rw [Matrix.det_mul]
    exact mul_pos (hPd t) (hQd t)

private theorem matPath_transvection (i j : ι) (hij : i ≠ j) (c : ℝ) :
    PositiveMatrixPath (Matrix.transvection i j c) := by
  refine ⟨fun t => Matrix.transvection i j (Real.smoothTransition t * c), ?_, ?_, ?_, ?_⟩
  · intro a b
    unfold Matrix.transvection
    simp only [Matrix.add_apply, Matrix.stdBasisMatrix, Matrix.of_apply]
    split_ifs <;> first
    | exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    | exact contDiff_const
  · intro t ht
    change Matrix.transvection i j (Real.smoothTransition t * c) = 1
    rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul, Matrix.transvection_zero]
  · intro t ht
    change Matrix.transvection i j (Real.smoothTransition t * c) = Matrix.transvection i j c
    rw [Real.smoothTransition.one_of_one_le ht, one_mul]
  · intro t
    rw [Matrix.det_transvection_of_ne _ _ hij]
    norm_num

private theorem positive_diag_path (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    PositiveMatrixPath (Matrix.diagonal d) := by
  refine ⟨fun t => Matrix.diagonal (fun i => 1 - Real.smoothTransition t +
      Real.smoothTransition t * d i), ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact (contDiff_const.sub Real.smoothTransition.contDiff).add
        (Real.smoothTransition.contDiff.mul contDiff_const)
    · exact contDiff_const
  · intro t ht
    simp [Real.smoothTransition.zero_of_nonpos ht, Matrix.diagonal_one]
  · intro t ht
    simp [Real.smoothTransition.one_of_one_le ht]
  · intro t
    rw [Matrix.det_diagonal]
    apply Finset.prod_pos
    intro i _
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    rcases eq_or_lt_of_le h0 with heq | hpos
    · rw [← heq]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1) (mul_pos hpos (hd i))

private def flipPair (i j : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1)

private theorem transvection_entry (i j a b : ι) (c : ℝ) (M : Matrix ι ι ℝ) :
    (Matrix.transvection i j c * M) a b =
      M a b + if a = i then c * M j b else 0 := by
  by_cases h : a = i
  · subst a
    simp [Matrix.transvection_mul_apply_same]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ h, if_neg h, add_zero]

private theorem flipPair_eq (i j : ι) (hij : i ≠ j) :
    flipPair i j =
      Matrix.transvection i j 1 * (Matrix.transvection j i (-1) *
       (Matrix.transvection i j 1 * (Matrix.transvection i j 1 *
        (Matrix.transvection j i (-1) * (Matrix.transvection i j 1 * 1))))) := by
  ext a b
  simp only [flipPair, Matrix.diagonal_apply, transvection_entry, Matrix.one_apply]
  by_cases hai : a = i
  · subst a
    by_cases hbi : i = b
    · subst b
      norm_num [hij, Ne.symm hij]
    · by_cases hbj : j = b
      · subst b
        norm_num [hij, Ne.symm hij]
      · norm_num [hbi, hbj, hij, Ne.symm hij]
  · by_cases haj : a = j
    · subst a
      by_cases hbi : i = b
      · subst b
        norm_num [hij, Ne.symm hij]
      · by_cases hbj : j = b
        · subst b
          norm_num [hij, Ne.symm hij]
        · norm_num [hbi, hbj, hij, Ne.symm hij]
    · by_cases hab : a = b
      · subst b
        simp [hai, haj]
      · simp [hai, haj, hab]

private theorem flipPair_path (i j : ι) (hij : i ≠ j) :
    PositiveMatrixPath (flipPair i j) := by
  rw [flipPair_eq i j hij]
  have hA := matPath_transvection i j hij 1
  have hB := matPath_transvection j i (Ne.symm hij) (-1)
  exact matPath_mul hA (matPath_mul hB (matPath_mul hA
    (matPath_mul hA (matPath_mul hB (matPath_mul hA matPath_one)))))

private theorem flipPair_det (i j : ι) (hij : i ≠ j) : (flipPair i j).det = 1 := by
  rw [flipPair_eq i j hij]
  simp [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hij,
    Matrix.det_transvection_of_ne _ _ (Ne.symm hij)]

private def negCount (d : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i => d i < 0).card

private theorem diagonal_path_aux (m : ℕ) : ∀ d : ι → ℝ,
    negCount d = m → 0 < (Matrix.diagonal d).det → PositiveMatrixPath (Matrix.diagonal d) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm hd
    have hnonzero : ∀ i, d i ≠ 0 := by
      intro i hi
      rw [Matrix.det_diagonal, ← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i), hi, mul_zero] at hd
      exact (lt_irrefl 0) hd
    by_cases hpos : ∀ i, 0 < d i
    · exact positive_diag_path d hpos
    · push_neg at hpos
      obtain ⟨i,hi⟩ := hpos
      have hi' : d i < 0 := lt_of_le_of_ne hi (hnonzero i)
      have hjex : ∃ j, j ≠ i ∧ d j < 0 := by
        by_contra hn
        push_neg at hn
        have hh : 0 < ∏ j ∈ Finset.univ.erase i, d j := by
          apply Finset.prod_pos
          intro j hj
          have hji := (Finset.mem_erase.mp hj).1
          exact lt_of_le_of_ne (hn j hji) (Ne.symm (hnonzero j))
        rw [Matrix.det_diagonal, ← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)] at hd
        linarith [mul_neg_of_pos_of_neg hh hi']
      obtain ⟨j,hji,hj⟩ := hjex
      let d' : ι → ℝ := fun k => if k = i ∨ k = j then -d k else d k
      have heq : flipPair i j * Matrix.diagonal d' = Matrix.diagonal d := by
        unfold flipPair
        rw [Matrix.diagonal_mul_diagonal]
        apply congrArg Matrix.diagonal
        funext k
        by_cases hk : k = i ∨ k = j <;> simp [d',hk]
      have hd' : 0 < (Matrix.diagonal d').det := by
        rw [← heq, Matrix.det_mul, flipPair_det i j (Ne.symm hji), one_mul] at hd
        exact hd
      have hlt : negCount d' < negCount d := by
        unfold negCount
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          by_cases hki : k = i
          · simpa [hki] using hi'
          · by_cases hkj : k = j
            · simpa [hkj] using hj
            · simpa [d',hki,hkj] using hk
        · intro he
          have hh : i ∈ Finset.univ.filter (fun k => d k < 0) := by simp [hi']
          rw [← he] at hh
          simp [d',hi'.le.not_lt] at hh
      have hp' := ih (negCount d') (hlt.trans_eq hm) d' rfl hd'
      rw [← heq]
      exact matPath_mul (flipPair_path i j (Ne.symm hji)) hp'

private theorem diagonal_path (d : ι → ℝ) (hd : 0 < (Matrix.diagonal d).det) :
    PositiveMatrixPath (Matrix.diagonal d) :=
  diagonal_path_aux (negCount d) d rfl hd

private theorem all_positive_paths (A : Matrix ι ι ℝ) (hA : 0 < A.det) :
    PositiveMatrixPath A := by
  apply Matrix.diagonal_transvection_induction PositiveMatrixPath A
  · intro d hd
    apply diagonal_path
    rwa [hd]
  · rintro ⟨i,j,hij,c⟩
    exact matPath_transvection i j hij c
  · intro B C hB hC
    exact matPath_mul hB hC

theorem smoothPositivePath :
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      0 < LinearMap.det e.toLinearEquiv.toLinearMap →
      ∃ Q : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
        ContDiff ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => Q z.1 z.2) ∧
        (∀ t : ℝ, t ≤ 0 → Q t = ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) ∧
        (∀ t : ℝ, 1 ≤ t → Q t = e) ∧
        (∀ t : ℝ, 0 < LinearMap.det (Q t).toLinearEquiv.toLinearMap) := by
  intro n e he
  let A := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  have hA : 0 < A.det := by rwa [LinearMap.det_toMatrix']
  obtain ⟨P,hP,hP0,hP1,hPd⟩ := all_positive_paths A hA
  let Q : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := fun t =>
    ((P t).toLinearEquiv' ((P t).invertibleOfIsUnitDet
      (isUnit_iff_ne_zero.mpr (hPd t).ne'))).toContinuousLinearEquiv
  have hQ : ∀ t, (Q t).toLinearEquiv.toLinearMap = Matrix.toLin' (P t) := by
    intro t
    exact Matrix.toLinearEquiv'_apply _ _
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · have hh : (fun z : ℝ × (Fin n → ℝ) => Q z.1 z.2) =
        (fun z => (P z.1) *ᵥ z.2) := by
      funext z
      change (Q z.1).toLinearEquiv.toLinearMap z.2 = _
      rw [hQ, Matrix.toLin'_apply]
    rw [hh]
    apply contDiff_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum (fun j _ => ((hP i j).comp contDiff_fst).mul
      (contDiff_pi.mp contDiff_snd j))
  · intro t ht
    ext v k
    have h := hQ t
    rw [hP0 t ht, Matrix.toLin'_one] at h
    exact congrFun (DFunLike.congr_fun h v) k
  · intro t ht
    ext v k
    have h := hQ t
    rw [hP1 t ht] at h
    change (Q t).toLinearEquiv.toLinearMap = Matrix.toLin' (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap) at h
    rw [Matrix.toLin'_toMatrix'] at h
    exact congrFun (DFunLike.congr_fun h v) k
  · intro t
    rw [hQ, LinearMap.det_toLin']
    exact hPd t

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
