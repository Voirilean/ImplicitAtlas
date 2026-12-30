import ImplicitAtlas.Specs.Full.AN.GluingGerm

/-!
# Euclidean inner product and pointwise `J`-holomorphic energy bounds

Elementary Euclidean inner product and squared-norm helpers on `AN.NeckTarget n`,
together with pointwise coercivity and energy comparison inequalities for an almost
complex structure `J` satisfying `‖J x - Jstd n‖ ≤ 1 / 20`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2

open ImplicitAtlas.Full
open scoped RealInnerProductSpace

/-- Standard Euclidean inner product on `NeckTarget n = ℝⁿ × ℝⁿ`. -/
def eInner {n : ℕ} (x y : AN.NeckTarget n) : ℝ :=
  @inner ℝ _ _ x.1 y.1 + @inner ℝ _ _ x.2 y.2

/-- Standard Euclidean squared norm on `NeckTarget n = ℝⁿ × ℝⁿ`. -/
def eNormSq {n : ℕ} (x : AN.NeckTarget n) : ℝ :=
  ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

lemma eNormSq_nonneg {n : ℕ} (x : AN.NeckTarget n) : 0 ≤ eNormSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma eInner_self {n : ℕ} (x : AN.NeckTarget n) : eInner x x = eNormSq x := by
  simp only [eInner, eNormSq, real_inner_self_eq_norm_sq]

lemma eInner_comm {n : ℕ} (x y : AN.NeckTarget n) : eInner x y = eInner y x := by
  simp only [eInner, real_inner_comm]

lemma eInner_add_left {n : ℕ} (x y z : AN.NeckTarget n) :
    eInner (x + y) z = eInner x z + eInner y z := by
  simp only [eInner, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

lemma eInner_add_right {n : ℕ} (x y z : AN.NeckTarget n) :
    eInner x (y + z) = eInner x y + eInner x z := by
  simp only [eInner, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

lemma eInner_sub_left {n : ℕ} (x y z : AN.NeckTarget n) :
    eInner (x - y) z = eInner x z - eInner y z := by
  simp only [eInner, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

lemma eNormSq_add {n : ℕ} (x y : AN.NeckTarget n) :
    eNormSq (x + y) = eNormSq x + 2 * eInner x y + eNormSq y := by
  rw [← eInner_self, eInner_add_left, eInner_add_right, eInner_add_right,
    eInner_self, eInner_self, eInner_comm y x]
  ring

lemma norm_sq_le_eNormSq {n : ℕ} (x : AN.NeckTarget n) : ‖x‖ ^ 2 ≤ eNormSq x := by
  rw [Prod.norm_def, eNormSq]
  rcases max_cases ‖x.1‖ ‖x.2‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith only [sq_nonneg ‖x.2‖]
  · rw [h]; linarith only [sq_nonneg ‖x.1‖]

lemma eNormSq_le_two_norm_sq {n : ℕ} (x : AN.NeckTarget n) : eNormSq x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Prod.norm_def, eNormSq]
  have h1 : ‖x.1‖ ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h2 : ‖x.2‖ ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith only [h1, h2]

lemma eInner_Jstd_self {n : ℕ} (x : AN.NeckTarget n) :
    eInner (AN.Jstd n x) (AN.Jstd n x) = eNormSq x := by
  simp only [eInner, eNormSq, AN.Jstd_apply, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]
  ring

lemma eNormSq_Jstd {n : ℕ} (x : AN.NeckTarget n) :
    eNormSq (AN.Jstd n x) = eNormSq x := by
  rw [← eInner_self, eInner_Jstd_self]

lemma eInner_Jstd_skew {n : ℕ} (x y : AN.NeckTarget n) :
    eInner (AN.Jstd n x) y = -eInner x (AN.Jstd n y) := by
  simp only [eInner, AN.Jstd_apply, inner_neg_left, inner_neg_right]
  ring

lemma eInner_sq_le {n : ℕ} (x y : AN.NeckTarget n) :
    (eInner x y) ^ 2 ≤ eNormSq x * eNormSq y := by
  have h1 : |@inner ℝ _ _ x.1 y.1| ≤ ‖x.1‖ * ‖y.1‖ := abs_real_inner_le_norm x.1 y.1
  have h2 : |@inner ℝ _ _ x.2 y.2| ≤ ‖x.2‖ * ‖y.2‖ := abs_real_inner_le_norm x.2 y.2
  have habs : |eInner x y| ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := by
    calc |eInner x y| ≤ |@inner ℝ _ _ x.1 y.1| + |@inner ℝ _ _ x.2 y.2| := abs_add_le _ _
      _ ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := add_le_add h1 h2
  have hsq : (eInner x y) ^ 2 ≤ (‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖) ^ 2 := by
    rw [← sq_abs (eInner x y)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs : (‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖) ^ 2 ≤ eNormSq x * eNormSq y := by
    rw [eNormSq, eNormSq]
    nlinarith [sq_nonneg (‖x.1‖ * ‖y.2‖ - ‖x.2‖ * ‖y.1‖)]
  exact hsq.trans hcs

/-- Elementary AM-GM consequence of Cauchy-Schwarz without square roots:
`|⟨J_std x, y⟩_E| ≤ |x|_E² + (1/4)|y|_E²`. -/
lemma abs_eInner_Jstd_le_amgm {n : ℕ} (x y : AN.NeckTarget n) :
    |eInner (AN.Jstd n x) y| ≤ eNormSq x + (1 / 4 : ℝ) * eNormSq y := by
  have hcs : (eInner (AN.Jstd n x) y) ^ 2 ≤ eNormSq x * eNormSq y := by
    have h := eInner_sq_le (AN.Jstd n x) y
    rwa [eNormSq_Jstd] at h
  have hsq : |eInner (AN.Jstd n x) y| ^ 2 ≤ (eNormSq x + (1 / 4 : ℝ) * eNormSq y) ^ 2 := by
    rw [sq_abs]
    nlinarith [hcs, sq_nonneg (eNormSq x - (1 / 4 : ℝ) * eNormSq y)]
  have hnn : 0 ≤ eNormSq x + (1 / 4 : ℝ) * eNormSq y :=
    add_nonneg (eNormSq_nonneg x) (mul_nonneg (by norm_num) (eNormSq_nonneg y))
  nlinarith only [hsq, hnn, abs_nonneg (eInner (AN.Jstd n x) y)]

lemma hasDerivAt_eInner {n : ℕ} {f g : ℝ → AN.NeckTarget n} {f' g' : AN.NeckTarget n}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => eInner (f x) (g x)) (eInner f' (g t) + eInner (f t) g') t := by
  have hf1 : HasDerivAt (fun x => (f x).1) f'.1 t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hf
  have hf2 : HasDerivAt (fun x => (f x).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hf
  have hg1 : HasDerivAt (fun x => (g x).1) g'.1 t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hg
  have hg2 : HasDerivAt (fun x => (g x).2) g'.2 t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hg
  have h1 := (hf1.inner ℝ hg1).add (hf2.inner ℝ hg2)
  convert h1 using 1
  simp only [eInner, real_inner_comm]
  ring

/-! ### Pointwise Cauchy-Riemann bounds for `‖L - J_std‖ ≤ 1 / 20` -/

lemma eNormSq_pert_le {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    eNormSq ((L - AN.Jstd n) v) ≤ (1 / 200 : ℝ) * eNormSq v := by
  have hnorm : ‖(L - AN.Jstd n) v‖ ≤ (1 / 20 : ℝ) * ‖v‖ :=
    ((L - AN.Jstd n).le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  have h1 := eNormSq_le_two_norm_sq ((L - AN.Jstd n) v)
  have h2 : ‖(L - AN.Jstd n) v‖ ^ 2 ≤ ((1 / 20 : ℝ) * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have h3 := norm_sq_le_eNormSq v
  nlinarith only [h1, h2, h3]

lemma abs_eInner_Jstd_pert_le {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    |eInner (AN.Jstd n v) ((L - AN.Jstd n) v)| ≤ (1 / 10 : ℝ) * eNormSq v := by
  have hcs := eInner_sq_le (AN.Jstd n v) ((L - AN.Jstd n) v)
  rw [eNormSq_Jstd] at hcs
  have hpert := eNormSq_pert_le hL v
  have hsq : |eInner (AN.Jstd n v) ((L - AN.Jstd n) v)| ^ 2 ≤ ((1 / 10 : ℝ) * eNormSq v) ^ 2 := by
    rw [sq_abs]
    nlinarith only [hcs, hpert, eNormSq_nonneg v]
  have hnn : 0 ≤ (1 / 10 : ℝ) * eNormSq v := mul_nonneg (by norm_num) (eNormSq_nonneg v)
  nlinarith only [hsq, hnn, abs_nonneg (eInner (AN.Jstd n v) ((L - AN.Jstd n) v))]

/-- Pointwise coercivity of the symplectic energy density:
`(9/10) |v|_E² ≤ ⟨J_std v, L v⟩_E`. -/
lemma nine_tenths_eNormSq_le_symp {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    (9 / 10 : ℝ) * eNormSq v ≤ eInner (AN.Jstd n v) (L v) := by
  have hsplit : L v = AN.Jstd n v + (L - AN.Jstd n) v := by
    simp [sub_add_cancel]
  rw [hsplit, eInner_add_right, eInner_Jstd_self]
  have habs := (abs_le.mp (abs_eInner_Jstd_pert_le hL v)).1
  linarith only [habs]

lemma symp_nonneg {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    0 ≤ eInner (AN.Jstd n v) (L v) := by
  linarith only [nine_tenths_eNormSq_le_symp hL v, eNormSq_nonneg v]

/-- Pointwise upper bound on `|L v|_E²` in terms of `|v|_E²`:
`|L v|_E² ≤ (121/100) |v|_E²`. -/
lemma eNormSq_apply_le {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    eNormSq (L v) ≤ (121 / 100 : ℝ) * eNormSq v := by
  have hsplit : L v = AN.Jstd n v + (L - AN.Jstd n) v := by
    simp [sub_add_cancel]
  rw [hsplit, eNormSq_add, eNormSq_Jstd]
  have habs := (abs_le.mp (abs_eInner_Jstd_pert_le hL v)).2
  have hpert := eNormSq_pert_le hL v
  linarith only [habs, hpert, eNormSq_nonneg v]

/-- Pointwise control of `|L v|_E²` by the symplectic energy density:
`|L v|_E² ≤ (3/2) ⟨J_std v, L v⟩_E`. -/
lemma eNormSq_apply_le_three_halves_symp {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    eNormSq (L v) ≤ (3 / 2 : ℝ) * eInner (AN.Jstd n v) (L v) := by
  have h1 := eNormSq_apply_le hL v
  have h2 := nine_tenths_eNormSq_le_symp hL v
  linarith only [h1, h2, eNormSq_nonneg v]

/-- Pointwise control of the sup-norm squared sum `‖v‖² + ‖L v‖²` by the symplectic energy density:
`‖v‖² + ‖L v‖² ≤ 3 ⟨J_std v, L v⟩_E`. -/
lemma norm_sq_sum_le_three_symp {n : ℕ} {L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hL : ‖L - AN.Jstd n‖ ≤ 1 / 20) (v : AN.NeckTarget n) :
    ‖v‖ ^ 2 + ‖L v‖ ^ 2 ≤ 3 * eInner (AN.Jstd n v) (L v) := by
  have h1 := norm_sq_le_eNormSq v
  have h2 := norm_sq_le_eNormSq (L v)
  have h3 := nine_tenths_eNormSq_le_symp hL v
  have h4 := eNormSq_apply_le_three_halves_symp hL v
  linarith only [h1, h2, h3, h4, eNormSq_nonneg v]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2
