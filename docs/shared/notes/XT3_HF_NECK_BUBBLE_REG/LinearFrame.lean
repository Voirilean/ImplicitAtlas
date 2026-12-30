import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Interface
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Linear frame conjugating `J(y₀)` to `i` and basic geometry of `bubbleUnitBall`

Given an almost complex structure `A₀` on `NeckTarget n = ℝⁿ × ℝⁿ` with `A₀² = -id` and
`‖A₀ - Jstd n‖ ≤ 1/2`, the map `T = (1/2) (id - Jstd ∘ A₀)` satisfies `Jstd ∘ T = T ∘ A₀` and
`‖T - id‖ ≤ 1/4`, hence is an invertible real-linear automorphism with uniform norm bounds
`‖T‖ ≤ 5/4` and `‖T⁻¹‖ ≤ 4/3`. Composing with the canonical real-linear equivalence
`neckToCn : NeckTarget n ≃L[ℝ] Cn n` yields a uniform frame `Φ : NeckTarget n ≃L[ℝ] Cn n`
sending `A₀` to multiplication by `i`.
-/

noncomputable section

open Set Metric Complex
open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg

/-- The canonical real-linear equivalence between `ℂ` and `ℝ × ℝ`. -/
def complexToProd : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM

@[simp] theorem complexToProd_apply (z : ℂ) : complexToProd z = (z.re, z.im) := rfl

@[simp] theorem complexToProd_symm_apply (p : ℝ × ℝ) : complexToProd.symm p = ⟨p.1, p.2⟩ := rfl

theorem abs_re_le_norm_c (z : ℂ) : |z.re| ≤ ‖z‖ := by
  rw [Complex.norm_eq_abs]
  exact Complex.abs_re_le_abs z

theorem abs_im_le_norm_c (z : ℂ) : |z.im| ≤ ‖z‖ := by
  rw [Complex.norm_eq_abs]
  exact Complex.abs_im_le_abs z

theorem norm_complexToProd_apply_le (z : ℂ) : ‖complexToProd z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact max_le (abs_re_le_norm_c z) (abs_im_le_norm_c z)

theorem norm_complexToProd_le : ‖(complexToProd : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  exact norm_complexToProd_apply_le z

theorem norm_complexToProd_symm_apply_le (p : ℝ × ℝ) : ‖complexToProd.symm p‖ ≤ 2 * ‖p‖ := by
  have h1 : (⟨p.1, p.2⟩ : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [complexToProd_symm_apply, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  linarith only [hp1, hp2]

theorem norm_complexToProd_symm_le : ‖(complexToProd.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  exact norm_complexToProd_symm_apply_le p

theorem bubbleUnitBall_isOpen (n : ℕ) : IsOpen (AN.bubbleUnitBall n) := by
  have hcont : Continuous (fun x : AN.NeckTarget n => ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) :=
    ((continuous_norm.comp continuous_fst).pow 2).add ((continuous_norm.comp continuous_snd).pow 2)
  exact isOpen_lt hcont continuous_const

theorem bubbleUnitBall_convex (n : ℕ) : Convex ℝ (AN.bubbleUnitBall n) := by
  intro x hx y hy a b ha hb hab
  change ‖(a • x + b • y).1‖ ^ 2 + ‖(a • x + b • y).2‖ ^ 2 < 1
  have h1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : ‖a • x.2 + b • y.2‖ ≤ a * ‖x.2‖ + b * ‖y.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 ≤ a * ‖x.1‖ ^ 2 + b * ‖y.1‖ ^ 2 := by
    have : 0 ≤ a * b * (‖x.1‖ - ‖y.1‖) ^ 2 := by positivity
    nlinarith [hab, this]
  have hsq2 : (a * ‖x.2‖ + b * ‖y.2‖) ^ 2 ≤ a * ‖x.2‖ ^ 2 + b * ‖y.2‖ ^ 2 := by
    have : 0 ≤ a * b * (‖x.2‖ - ‖y.2‖) ^ 2 := by positivity
    nlinarith [hab, this]
  have hsq1' : ‖a • x.1 + b • y.1‖ ^ 2 ≤ (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2' : ‖a • x.2 + b • y.2‖ ^ 2 ≤ (a * ‖x.2‖ + b * ‖y.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hx' : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < 1 := hx
  have hy' : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < 1 := hy
  have hcomb : a * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith only [hab]
      subst hb1
      linarith only [hy']
    · have hby : b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) ≤ b * 1 :=
        mul_le_mul_of_nonneg_left hy'.le hb
      have hax : a * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) < a * 1 :=
        mul_lt_mul_of_pos_left hx' ha'
      linarith only [hax, hby, hab]
  change ‖a • x.1 + b • y.1‖ ^ 2 + ‖a • x.2 + b • y.2‖ ^ 2 < 1
  linarith only [hsq1', hsq2', hsq1, hsq2, hcomb]

/-- Canonical real-linear equivalence `NeckTarget n ≃L[ℝ] Cn n` via `(a, b) ↦ a + i b`. -/
def neckToCn (n : ℕ) : AN.NeckTarget n ≃L[ℝ] Cn n :=
  let toLin : AN.NeckTarget n →ₗ[ℝ] Cn n :=
    { toFun := fun x => (WithLp.equiv 2 (Fin n → ℂ)).symm fun i => ⟨x.1 i, x.2 i⟩
      map_add' := fun x y => by
        ext i
        apply Complex.ext <;> simp
      map_smul' := fun r x => by
        ext i
        apply Complex.ext <;> simp }
  let invLin : Cn n →ₗ[ℝ] AN.NeckTarget n :=
    { toFun := fun z =>
        ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i => (z i).re,
         (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => (z i).im)
      map_add' := fun z w => by
        ext i <;> simp
      map_smul' := fun r z => by
        ext i <;> simp }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toLin
      invFun := invLin
      left_inv := fun x => by
        ext i <;> rfl
      right_inv := fun z => by
        ext i
        apply Complex.ext <;> rfl }

@[simp] theorem neckToCn_apply (n : ℕ) (x : AN.NeckTarget n) (i : Fin n) :
    neckToCn n x i = ⟨x.1 i, x.2 i⟩ := rfl

@[simp] theorem neckToCn_symm_fst (n : ℕ) (z : Cn n) (i : Fin n) :
    ((neckToCn n).symm z).1 i = (z i).re := rfl

@[simp] theorem neckToCn_symm_snd (n : ℕ) (z : Cn n) (i : Fin n) :
    ((neckToCn n).symm z).2 i = (z i).im := rfl

theorem neckToCn_Jstd (n : ℕ) (x : AN.NeckTarget n) :
    neckToCn n (AN.Jstd n x) = I • neckToCn n x := by
  ext i
  apply Complex.ext <;> simp [AN.Jstd_apply]

theorem norm_sq_neckToCn (n : ℕ) (x : AN.NeckTarget n) :
    ‖neckToCn n x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neckToCn_apply, Real.norm_eq_abs, Real.norm_eq_abs, _root_.sq_abs, _root_.sq_abs,
    Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  ring

theorem norm_neckToCn_le (n : ℕ) : ‖(neckToCn n : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  change ‖neckToCn n x‖ ≤ 2 * ‖x‖
  have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have hsq : ‖neckToCn n x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [norm_sq_neckToCn]
    have hx1 : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hx2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg ‖x‖]
  nlinarith [norm_nonneg (neckToCn n x), norm_nonneg x]

theorem norm_neckToCn_symm_le (n : ℕ) : ‖((neckToCn n).symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖(neckToCn n).symm z‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def]
  have hsq := norm_sq_neckToCn n ((neckToCn n).symm z)
  rw [(neckToCn n).apply_symm_apply] at hsq
  have h1 : ‖((neckToCn n).symm z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖((neckToCn n).symm z).2‖]
  have h2 : ‖((neckToCn n).symm z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖((neckToCn n).symm z).1‖]
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg ((neckToCn n).symm z).1, norm_nonneg z]
  · nlinarith [norm_nonneg ((neckToCn n).symm z).2, norm_nonneg z]

theorem norm_Jstd_le (n : ℕ) : ‖AN.Jstd n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, AN.Jstd_apply, Prod.norm_def, Prod.norm_def, norm_neg, max_comm]

theorem Jstd_Jstd (n : ℕ) (x : AN.NeckTarget n) : AN.Jstd n (AN.Jstd n x) = -x := by
  exact Prod.ext (by simp [AN.Jstd_apply]) (by simp [AN.Jstd_apply])

/-- Given `A₀` on `NeckTarget n` with `A₀² = -id` and `‖A₀ - Jstd n‖ ≤ 1/2`, construct a
uniformly bounded real-linear equivalence `Φ : NeckTarget n ≃L[ℝ] Cn n` with `Φ (A₀ v) = I • Φ v`,
`‖Φ‖ ≤ 3`, and `‖Φ⁻¹‖ ≤ 2`. -/
theorem exists_conjugateFrame (n : ℕ) (A₀ : AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
    (hsq : ∀ v, A₀ (A₀ v) = -v) (hnear : ‖A₀ - AN.Jstd n‖ ≤ 1 / 2) :
    ∃ Φ : AN.NeckTarget n ≃L[ℝ] Cn n,
      (∀ v, Φ (A₀ v) = I • Φ v) ∧
      ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3 ∧
      ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2 := by
  set idL : AN.NeckTarget n →L[ℝ] AN.NeckTarget n := ContinuousLinearMap.id ℝ (AN.NeckTarget n)
  set T : AN.NeckTarget n →L[ℝ] AN.NeckTarget n :=
    (2 : ℝ)⁻¹ • (idL - (AN.Jstd n).comp A₀) with hTdef
  set E : AN.NeckTarget n →L[ℝ] AN.NeckTarget n := idL - T with hEdef
  have hEeq : E = (2 : ℝ)⁻¹ • ((AN.Jstd n).comp (A₀ - AN.Jstd n)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [E, T, idL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub, Jstd_Jstd]
    module
  have hEnorm : ‖E‖ ≤ 1 / 4 := by
    have h0 : ‖E‖ ≤ ‖(2 : ℝ)⁻¹‖ * ‖(AN.Jstd n).comp (A₀ - AN.Jstd n)‖ := by
      rw [hEeq]
      exact norm_smul_le (2 : ℝ)⁻¹ ((AN.Jstd n).comp (A₀ - AN.Jstd n))
    rw [Real.norm_of_nonneg (by norm_num)] at h0
    have h1 := ContinuousLinearMap.opNorm_comp_le (AN.Jstd n) (A₀ - AN.Jstd n)
    have h2 : ‖AN.Jstd n‖ * ‖A₀ - AN.Jstd n‖ ≤ 1 * (1 / 2) :=
      mul_le_mul (norm_Jstd_le n) hnear (norm_nonneg _) zero_le_one
    linarith only [h0, h1, h2]
  have hElt : ‖E‖ < 1 := by linarith only [hEnorm]
  let u : (AN.NeckTarget n →L[ℝ] AN.NeckTarget n)ˣ := Units.oneSub E hElt
  have hu_val : (u : AN.NeckTarget n →L[ℝ] AN.NeckTarget n) = T := by
    change 1 - E = T
    show idL - (idL - T) = T
    abel
  let Tinv : AN.NeckTarget n →L[ℝ] AN.NeckTarget n := (u⁻¹ : (AN.NeckTarget n →L[ℝ] AN.NeckTarget n)ˣ)
  have hT_comp_Tinv : T.comp Tinv = idL := by
    rw [← hu_val]
    exact u.mul_inv
  have hTinv_comp_T : Tinv.comp T = idL := by
    rw [← hu_val]
    exact u.inv_mul
  have hTnorm : ‖T‖ ≤ 5 / 4 := by
    have h1 : T = idL - E := by
      show T = idL - (idL - T)
      abel
    rw [h1]
    have h2 := norm_sub_le idL E
    have hid : ‖idL‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h2, hid, hEnorm]
  have hTinv_norm : ‖Tinv‖ ≤ 4 / 3 := by
    have heq : Tinv = idL + E.comp Tinv := by
      have h1 : (idL - E).comp Tinv = idL := by
        have : idL - E = T := by show idL - (idL - T) = T; abel
        rw [this, hT_comp_Tinv]
      refine ContinuousLinearMap.ext fun v => ?_
      have hv := congrArg (fun L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply] at hv ⊢
      exact eq_add_of_sub_eq hv
    have h1 : ‖Tinv‖ ≤ ‖idL‖ + ‖E.comp Tinv‖ := by
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have h2 : ‖E.comp Tinv‖ ≤ ‖E‖ * ‖Tinv‖ := ContinuousLinearMap.opNorm_comp_le E Tinv
    have h3 : ‖E‖ * ‖Tinv‖ ≤ (1 / 4) * ‖Tinv‖ :=
      mul_le_mul_of_nonneg_right hEnorm (norm_nonneg _)
    have hid : ‖idL‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h1, h2, h3, hid]
  let Teq : AN.NeckTarget n ≃L[ℝ] AN.NeckTarget n :=
    { toLinearMap := T.toLinearMap
      invFun := Tinv
      left_inv := fun v => by
        have hv := congrArg (fun L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n => L v) hTinv_comp_T
        exact hv
      right_inv := fun v => by
        have hv := congrArg (fun L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n => L v) hT_comp_Tinv
        exact hv
      continuous_toFun := T.continuous
      continuous_invFun := Tinv.continuous }
  have hTeq_J : ∀ v, AN.Jstd n (Teq v) = Teq (A₀ v) := by
    intro v
    change AN.Jstd n (T v) = T (A₀ v)
    simp only [T, idL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_smul, map_sub,
      Jstd_Jstd, hsq, map_neg, sub_neg_eq_add]
    congr 1
    abel
  let Φ : AN.NeckTarget n ≃L[ℝ] Cn n := Teq.trans (neckToCn n)
  refine ⟨Φ, fun v => ?_, ?_, ?_⟩
  · change neckToCn n (Teq (A₀ v)) = I • neckToCn n (Teq v)
    rw [← hTeq_J v, neckToCn_Jstd]
  · have hcomp : (Φ : AN.NeckTarget n →L[ℝ] Cn n) = (neckToCn n : AN.NeckTarget n →L[ℝ] Cn n).comp T := rfl
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := mul_le_mul (norm_neckToCn_le n) hTnorm (norm_nonneg _) (by norm_num)
    linarith only [h1]
  · have hcomp : (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n) =
        Tinv.comp ((neckToCn n).symm : Cn n →L[ℝ] AN.NeckTarget n) := rfl
    rw [hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := mul_le_mul hTinv_norm (norm_neckToCn_symm_le n) (norm_nonneg _) (by norm_num)
    linarith only [h1]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg
end
