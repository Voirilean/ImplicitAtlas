import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Euclidean

/-!
# 1-periodic loop action / isoperimetric inequality

For any `C¹` loop `γ : [0, 1] → NeckTarget n` with `γ 1 = γ 0`, we prove the elementary
isoperimetric inequality
`|(1 / 2) ∫_0^1 ⟨J_std (γ t), γ'(t)⟩_E dt| ≤ (1 / 4) ∫_0^1 |γ'(t)|_E² dt`.

Proof outline:
1. Subtracting the constant value `c = γ (1 / 2)` does not change the action integral because
   `∫_0^1 ⟨J_std c, γ'(t)⟩_E dt = ⟨J_std c, γ 1 - γ 0⟩_E = 0`.
2. By FTC and Cauchy-Schwarz on the subinterval between `1 / 2` and `t`,
   `|γ t - γ (1 / 2)|_E² ≤ |t - 1 / 2| ∫_0^1 |γ' τ|_E² dτ`.
3. Integrating `|t - 1 / 2|` over `[0, 1]` yields `1 / 4`, and combining with the pointwise
   AM-GM bound `|⟨J_std x, y⟩_E| ≤ |x|_E² + (1 / 4)|y|_E²` gives the constant `1 / 4`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2

open MeasureTheory Filter Topology
open ImplicitAtlas.Full

private lemma integral_sq_le_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ τ in a..b, g τ) ^ 2 ≤ (b - a) * ∫ τ in a..b, (g τ) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, le_refl]
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    set m : ℝ := (∫ τ in a..b, g τ) / (b - a)
    have hnn : 0 ≤ ∫ τ in a..b, (g τ - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hint1 : IntervalIntegrable (fun τ => (g τ) ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable (fun τ => (2 * m) * g τ) volume a b :=
      (continuousOn_const.mul hg).intervalIntegrable_of_Icc hab
    have hint3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume a b :=
      intervalIntegrable_const
    have hexp : (∫ τ in a..b, (g τ - m) ^ 2) =
        (∫ τ in a..b, (g τ) ^ 2) - (2 * m) * (∫ τ in a..b, g τ) + (b - a) * m ^ 2 := by
      have hfun : (fun τ => (g τ - m) ^ 2) = fun τ => ((g τ) ^ 2 - (2 * m) * g τ) + m ^ 2 := by
        funext τ; ring
      rw [hfun, intervalIntegral.integral_add (hint1.sub hint2) hint3,
        intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    have hm : m * (b - a) = ∫ τ in a..b, g τ := div_mul_cancel₀ _ hpos.ne'
    have hmul : 0 ≤ (b - a) * ((∫ τ in a..b, (g τ) ^ 2) - (2 * m) * (∫ τ in a..b, g τ) +
        (b - a) * m ^ 2) := mul_nonneg hpos.le (hexp ▸ hnn)
    nlinarith only [hmul, hm]

/-- Fundamental theorem of calculus plus Cauchy-Schwarz on `[0, 1]`:
for any `C¹` curve `f : [0, 1] → E`, `‖f b - f a‖² ≤ |b - a| ∫_0^1 ‖f' τ‖² dτ`. -/
lemma norm_sub_sq_le_abs_mul_integral_deriv_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E}
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (hf' : ContinuousOn f' (Set.Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖f b - f a‖ ^ 2 ≤ |b - a| * ∫ τ in Set.Icc (0 : ℝ) 1, ‖f' τ‖ ^ 2 := by
  have hle_case : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x ≤ y →
      ‖f y - f x‖ ^ 2 ≤ (y - x) * ∫ τ in Set.Icc (0 : ℝ) 1, ‖f' τ‖ ^ 2 := by
    intro x y hx hy hxy
    have hsub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨le_trans hx.1 hτ.1, le_trans hτ.2 hy.2⟩
    have hf'_sub : ContinuousOn f' (Set.Icc x y) := hf'.mono hsub
    have hftc : (∫ τ in x..y, f' τ) = f y - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hf τ (hsub (by rwa [Set.uIcc_of_le hxy] at hτ)))
        (hf'_sub.intervalIntegrable_of_Icc hxy)
    have hnorm : ‖f y - f x‖ ≤ ∫ τ in x..y, ‖f' τ‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hxy
    have hsq1 : ‖f y - f x‖ ^ 2 ≤ (∫ τ in x..y, ‖f' τ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (∫ τ in x..y, ‖f' τ‖) ^ 2 ≤ (y - x) * ∫ τ in x..y, ‖f' τ‖ ^ 2 :=
      integral_sq_le_mul_integral_sq hxy hf'_sub.norm
    have hmono : (∫ τ in x..y, ‖f' τ‖ ^ 2) ≤ ∫ τ in Set.Icc (0 : ℝ) 1, ‖f' τ‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hxy, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set
        ((hf'.norm.pow 2).integrableOn_Icc)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    exact (hsq1.trans hcs).trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hxy))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle_case a b ha hb hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub, norm_sub_rev]
    exact hle_case b a hb ha hba

/-- Euclidean version of the 1D Poincaré difference bound on `NeckTarget n`. -/
lemma eNormSq_sub_le_abs_mul_integral_deriv_sq {n : ℕ} {γ γ' : ℝ → AN.NeckTarget n}
    (hγ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' τ) τ)
    (hγ' : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    eNormSq (γ b - γ a) ≤ |b - a| * ∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (γ' τ) := by
  have h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).1) (γ' τ).1 τ := fun τ hτ =>
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ)
  have h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2) (γ' τ).2 τ := fun τ hτ =>
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ)
  have hc1 : ContinuousOn (fun τ => (γ' τ).1) (Set.Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn hγ'
  have hc2 : ContinuousOn (fun τ => (γ' τ).2) (Set.Icc (0 : ℝ) 1) :=
    continuous_snd.comp_continuousOn hγ'
  have hb1 := norm_sub_sq_le_abs_mul_integral_deriv_sq h1 hc1 ha hb
  have hb2 := norm_sub_sq_le_abs_mul_integral_deriv_sq h2 hc2 ha hb
  have hadd : (∫ τ in Set.Icc (0 : ℝ) 1, ‖(γ' τ).1‖ ^ 2) +
      (∫ τ in Set.Icc (0 : ℝ) 1, ‖(γ' τ).2‖ ^ 2) =
      ∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (γ' τ) := by
    rw [← MeasureTheory.integral_add ((hc1.norm.pow 2).integrableOn_Icc)
      ((hc2.norm.pow 2).integrableOn_Icc)]
    rfl
  rw [eNormSq, Prod.fst_sub, Prod.snd_sub, ← hadd, mul_add]
  linarith only [hb1, hb2]

private lemma integral_abs_sub_half :
    (∫ t in Set.Icc (0 : ℝ) 1, |t - 1 / 2|) = 1 / 4 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun t : ℝ => |t - 1 / 2|) :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hleft : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |t - 1 / 2|) = 1 / 8 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |t - 1 / 2|) =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 / 2 - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [abs_of_nonpos (by linarith only [ht.2])]
      ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => x / 2 - x ^ 2 / 2) (1 / 2 - t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert hp using 1
        ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 (1 / 2))]
    norm_num
  have hright : (∫ t in (1 / 2 : ℝ)..(1 : ℝ), |t - 1 / 2|) = 1 / 8 := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..(1 : ℝ), |t - 1 / 2|) =
        ∫ t in (1 / 2 : ℝ)..(1 : ℝ), (t - 1 / 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact abs_of_nonneg (by linarith only [ht.1])
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) (1 : ℝ),
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x / 2) (t - 1 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert hp using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable (1 / 2) 1)]
    norm_num
  linarith only [hleft, hright]

/-- Elementary isoperimetric inequality for a `C¹` closed loop `γ : [0, 1] → NeckTarget n`:
`|(1/2) ∫_0^1 ⟨J_std (γ t), γ' t⟩_E dt| ≤ (1/4) ∫_0^1 |γ' t|_E² dt`. -/
lemma loop_action_abs_le {n : ℕ} {γ γ' : ℝ → AN.NeckTarget n}
    (hγ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' τ) τ)
    (hγ' : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    (hclosed : γ 1 = γ 0) :
    |(1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t)) (γ' t)| ≤
      (1 / 4 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ' t) := by
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := fun τ hτ =>
    (hγ τ hτ).continuousAt.continuousWithinAt
  set c : AN.NeckTarget n := γ (1 / 2)
  have hconst_int : (∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n c) (γ' t)) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => eInner (AN.Jstd n c) (γ τ)) (eInner (AN.Jstd n c) (γ' t)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have h := hasDerivAt_eInner (hasDerivAt_const t (AN.Jstd n c)) (hγ t ht)
      simpa [eInner] using h
    have hc : ContinuousOn (fun t => eInner (AN.Jstd n c) (γ' t)) (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_const.inner (continuous_fst.comp_continuousOn hγ')).add
        (continuousOn_const.inner (continuous_snd.comp_continuousOn hγ'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)), hclosed, sub_self]
  have hc_int1 : ContinuousOn (fun t => eInner (AN.Jstd n (γ t)) (γ' t)) (Set.Icc (0 : ℝ) 1) := by
    have hJ : ContinuousOn (fun t => AN.Jstd n (γ t)) (Set.Icc (0 : ℝ) 1) :=
      (AN.Jstd n).continuous.comp_continuousOn hγ_cont
    exact ((continuous_fst.comp_continuousOn hJ).inner (continuous_fst.comp_continuousOn hγ')).add
      ((continuous_snd.comp_continuousOn hJ).inner (continuous_snd.comp_continuousOn hγ'))
  have hc_int2 : ContinuousOn (fun t => eInner (AN.Jstd n c) (γ' t)) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.inner (continuous_fst.comp_continuousOn hγ')).add
      (continuousOn_const.inner (continuous_snd.comp_continuousOn hγ'))
  have hshift : (∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t)) (γ' t)) =
      ∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t - c)) (γ' t) := by
    have hsub : (∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t - c)) (γ' t)) =
        (∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t)) (γ' t)) -
          ∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n c) (γ' t) := by
      have hfun : (fun t => eInner (AN.Jstd n (γ t - c)) (γ' t)) =
          fun t => eInner (AN.Jstd n (γ t)) (γ' t) - eInner (AN.Jstd n c) (γ' t) := by
        funext t
        rw [map_sub, eInner_sub_left]
      rw [hfun]
      exact MeasureTheory.integral_sub hc_int1.integrableOn_Icc hc_int2.integrableOn_Icc
    linarith only [hsub, hconst_int]
  rw [hshift, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hc_diff : ContinuousOn (fun t => eInner (AN.Jstd n (γ t - c)) (γ' t)) (Set.Icc (0 : ℝ) 1) := by
    have hJ : ContinuousOn (fun t => AN.Jstd n (γ t - c)) (Set.Icc (0 : ℝ) 1) :=
      (AN.Jstd n).continuous.comp_continuousOn (hγ_cont.sub continuousOn_const)
    exact ((continuous_fst.comp_continuousOn hJ).inner (continuous_fst.comp_continuousOn hγ')).add
      ((continuous_snd.comp_continuousOn hJ).inner (continuous_snd.comp_continuousOn hγ'))
  have hc_eNorm_diff : ContinuousOn (fun t => eNormSq (γ t - c)) (Set.Icc (0 : ℝ) 1) := by
    have hsub : ContinuousOn (fun t => γ t - c) (Set.Icc (0 : ℝ) 1) :=
      hγ_cont.sub continuousOn_const
    exact ((continuous_fst.comp_continuousOn hsub).norm.pow 2).add
      ((continuous_snd.comp_continuousOn hsub).norm.pow 2)
  have hc_eNorm_deriv : ContinuousOn (fun t => eNormSq (γ' t)) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_fst.comp_continuousOn hγ').norm.pow 2).add
      ((continuous_snd.comp_continuousOn hγ').norm.pow 2)
  have habs_int : |∫ t in Set.Icc (0 : ℝ) 1, eInner (AN.Jstd n (γ t - c)) (γ' t)| ≤
      ∫ t in Set.Icc (0 : ℝ) 1, |eInner (AN.Jstd n (γ t - c)) (γ' t)| :=
    abs_integral_le_integral_abs
  have hamgm_int : (∫ t in Set.Icc (0 : ℝ) 1, |eInner (AN.Jstd n (γ t - c)) (γ' t)|) ≤
      (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ t - c)) +
        (1 / 4 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ' t) := by
    have hmono : (∫ t in Set.Icc (0 : ℝ) 1, |eInner (AN.Jstd n (γ t - c)) (γ' t)|) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, (eNormSq (γ t - c) + (1 / 4 : ℝ) * eNormSq (γ' t)) :=
      MeasureTheory.setIntegral_mono_on hc_diff.abs.integrableOn_Icc
        (hc_eNorm_diff.add (continuousOn_const.mul hc_eNorm_deriv)).integrableOn_Icc
        measurableSet_Icc (fun t _ => abs_eInner_Jstd_le_amgm (γ t - c) (γ' t))
    have hadd : (∫ t in Set.Icc (0 : ℝ) 1, (eNormSq (γ t - c) + (1 / 4 : ℝ) * eNormSq (γ' t))) =
        (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ t - c)) +
          (1 / 4 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ' t) := by
      rw [MeasureTheory.integral_add hc_eNorm_diff.integrableOn_Icc
        (continuousOn_const.mul hc_eNorm_deriv).integrableOn_Icc, integral_mul_left]
    linarith only [hmono, hadd]
  have hpoinc : (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ t - c)) ≤
      (1 / 4 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ' t) := by
    set E0 : ℝ := ∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (γ' τ)
    have hc_rhs : ContinuousOn (fun t : ℝ => |t - 1 / 2| * E0) (Set.Icc (0 : ℝ) 1) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn.mul continuousOn_const
    have hmono : (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (γ t - c)) ≤
        ∫ t in Set.Icc (0 : ℝ) 1, |t - 1 / 2| * E0 := by
      refine MeasureTheory.setIntegral_mono_on hc_eNorm_diff.integrableOn_Icc
        hc_rhs.integrableOn_Icc measurableSet_Icc ?_
      intro t ht
      exact eNormSq_sub_le_abs_mul_integral_deriv_sq hγ hγ'
        (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ht
    have hmul : (∫ t in Set.Icc (0 : ℝ) 1, |t - 1 / 2| * E0) = (1 / 4 : ℝ) * E0 := by
      rw [integral_mul_right, integral_abs_sub_half]
    linarith only [hmono, hmul]
  linarith only [habs_int, hamgm_int, hpoinc]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2
