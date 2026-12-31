import Mathlib

/-!
# Calculus Helpers for the Quantitative C² Implicit Function Theorem

Provides:
- `norm_iteratedFDeriv_two_eq`: `‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖`.
- `ringInverse_hasFDerivAt_and_contDiffAt`: Fréchet derivative and continuity of
  `Ring.inverse` at a unit in `Y →L[ℝ] Y`.
- `isUnit_symm_comp_and_norm_inv_le`: Neumann-series invertibility and norm bound `≤ 2`.
-/

noncomputable section

open Set Metric Topology Filter ContinuousLinearMap

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖`. -/
lemma norm_iteratedFDeriv_two_eq (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h1 : iteratedFDeriv ℝ 2 f x =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F).symm
        (fderiv ℝ (iteratedFDeriv ℝ 1 f) x) := by
    rw [iteratedFDeriv_succ_eq_comp_left]; rfl
  rw [h1, LinearIsometryEquiv.norm_map]
  have h2 : iteratedFDeriv ℝ 1 f =
      (continuousMultilinearCurryFin1 ℝ E F).symm ∘ (fderiv ℝ f) := by
    ext y m; simp [iteratedFDeriv_one_apply]
  rw [h2]
  let e := (continuousMultilinearCurryFin1 ℝ E F).symm
  have h3 : fderiv ℝ (e ∘ fderiv ℝ f) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
    · exact (e.toContinuousLinearEquiv.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    · have hnd : ¬DifferentiableAt ℝ (e ∘ fderiv ℝ f) x := by
        intro h
        have hcomp := e.symm.toContinuousLinearEquiv.differentiableAt.comp x h
        have heq : (e.symm.toContinuousLinearEquiv ∘ (e ∘ fderiv ℝ f)) = fderiv ℝ f := by
          ext y v; simp [e]
        rw [heq] at hcomp; exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, comp_zero]
  rw [h3]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) fun v => ?_
    change ‖e (fderiv ℝ (fderiv ℝ f) x v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖
    rw [e.norm_map]
    exact le_opNorm _ _
  · refine opNorm_le_bound _ (norm_nonneg (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) x))) fun v => ?_
    have hv := le_opNorm (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) x)) v
    change ‖e (fderiv ℝ (fderiv ℝ f) x v)‖ ≤ _ at hv
    rwa [e.norm_map] at hv

/-- Differentiability and continuity of `Ring.inverse` at a unit in `Y →L[ℝ] Y`. -/
lemma ringInverse_hasFDerivAt_and_contDiffAt
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (u : (Y →L[ℝ] Y)ˣ) :
    HasFDerivAt (Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y))
      (-(((ContinuousLinearMap.compL ℝ Y Y Y).flip (↑u⁻¹ : Y →L[ℝ] Y)).comp
        (ContinuousLinearMap.compL ℝ Y Y Y (↑u⁻¹ : Y →L[ℝ] Y)))) (↑u : Y →L[ℝ] Y) ∧
    ContinuousAt (Ring.inverse : (Y →L[ℝ] Y) → (Y →L[ℝ] Y)) (↑u : Y →L[ℝ] Y) := by
  let a : Y →L[ℝ] Y := ↑u
  let b : Y →L[ℝ] Y := ↑u⁻¹
  let D : (Y →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] Y) :=
    -(((ContinuousLinearMap.compL ℝ Y Y Y).flip b).comp (ContinuousLinearMap.compL ℝ Y Y Y b))
  have hba : b * a = 1 := Units.inv_mul u
  have hab : a * b = 1 := Units.mul_inv u
  let δ : ℝ := 1 / (2 * (‖b‖ + 1))
  have hδ : 0 < δ := by positivity
  have hnear : ∀ h : Y →L[ℝ] Y, ‖h‖ < δ →
      IsUnit (a + h) ∧ ‖Ring.inverse (a + h)‖ ≤ 2 * ‖b‖ ∧
        Ring.inverse (a + h) - b = -(b * h * Ring.inverse (a + h)) := by
    intro h hh
    have hbh : ‖b * h‖ < 1 / 2 := by
      calc ‖b * h‖ ≤ ‖b‖ * ‖h‖ := norm_mul_le b h
        _ ≤ (‖b‖ + 1) * ‖h‖ := by gcongr; linarith
        _ < (‖b‖ + 1) * δ := by gcongr
        _ = 1 / 2 := by dsimp [δ]; field_simp; ring
    have hu1 : IsUnit (1 + b * h) := by
      simpa [sub_neg_eq_add] using
        isUnit_one_sub_of_norm_lt_one (x := -(b * h)) (by rw [norm_neg]; linarith)
    have hfac : a + h = a * (1 + b * h) := by
      rw [mul_add, mul_one, ← mul_assoc, hab, one_mul]
    have hu_ah : IsUnit (a + h) := hfac ▸ u.isUnit.mul hu1
    have hmul_r : (a + h) * Ring.inverse (a + h) = 1 := Ring.mul_inverse_cancel _ hu_ah
    have hdiff : Ring.inverse (a + h) - b = -(b * h * Ring.inverse (a + h)) := by
      have h1 : Ring.inverse (a + h) + b * h * Ring.inverse (a + h) = b := by
        have h0 : b * (a + h) * Ring.inverse (a + h) = b := by rw [mul_assoc, hmul_r, mul_one]
        rwa [mul_add, hba, add_mul, one_mul] at h0
      calc Ring.inverse (a + h) - b
          = Ring.inverse (a + h) - (Ring.inverse (a + h) + b * h * Ring.inverse (a + h)) := by
            rw [h1]
        _ = -(b * h * Ring.inverse (a + h)) := by rw [sub_add_cancel_left]
    have hnorm : ‖Ring.inverse (a + h)‖ ≤ 2 * ‖b‖ := by
      have h1 : ‖Ring.inverse (a + h)‖ ≤ ‖b‖ + (1 / 2) * ‖Ring.inverse (a + h)‖ := by
        have heq : Ring.inverse (a + h) = b - (b * h) * Ring.inverse (a + h) := by
          rw [sub_eq_add_neg, ← hdiff]; abel
        calc ‖Ring.inverse (a + h)‖ = ‖b - (b * h) * Ring.inverse (a + h)‖ := congrArg norm heq
          _ ≤ ‖b‖ + ‖(b * h) * Ring.inverse (a + h)‖ := norm_sub_le _ _
          _ ≤ ‖b‖ + ‖b * h‖ * ‖Ring.inverse (a + h)‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ ‖b‖ + (1 / 2) * ‖Ring.inverse (a + h)‖ := by gcongr
      linarith
    exact ⟨hu_ah, hnorm, hdiff⟩
  have hhas : HasFDerivAt Ring.inverse D a := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let r : ℝ := min δ (c / (2 * ‖b‖ ^ 3 + 1))
    have hr : 0 < r := lt_min hδ (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : Y →L[ℝ] Y) hr] with h hh
    have hh_norm : ‖h‖ < r := by simpa [mem_ball, dist_zero_right] using hh
    obtain ⟨_, hinv_le, hdiff⟩ := hnear h (lt_of_lt_of_le hh_norm (min_le_left _ _))
    have hrem : Ring.inverse (a + h) - Ring.inverse a - D h =
        (b * h) * (b * h * Ring.inverse (a + h)) := by
      have ha_inv : Ring.inverse a = b := Ring.inverse_unit u
      have hDh : D h = -(b * h * b) := rfl
      rw [ha_inv, hDh, hdiff, sub_neg_eq_add]
      calc -(b * h * Ring.inverse (a + h)) + b * h * b
          = -(b * h * (Ring.inverse (a + h) - b)) := by rw [mul_sub, neg_sub]; abel
        _ = -(b * h * -(b * h * Ring.inverse (a + h))) := by rw [hdiff]
        _ = (b * h) * (b * h * Ring.inverse (a + h)) := by rw [mul_neg, neg_neg]
    rw [hrem]
    have hbound : ‖(b * h) * (b * h * Ring.inverse (a + h))‖ ≤ (2 * ‖b‖ ^ 3 + 1) * ‖h‖ * ‖h‖ := by
      calc ‖(b * h) * (b * h * Ring.inverse (a + h))‖
          ≤ ‖b * h‖ * ‖b * h * Ring.inverse (a + h)‖ := norm_mul_le _ _
        _ ≤ (‖b‖ * ‖h‖) * ((‖b‖ * ‖h‖) * (2 * ‖b‖)) := by
            gcongr
            · exact norm_mul_le _ _
            · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ = 2 * ‖b‖ ^ 3 * ‖h‖ * ‖h‖ := by ring
        _ ≤ (2 * ‖b‖ ^ 3 + 1) * ‖h‖ * ‖h‖ := by nlinarith [sq_nonneg ‖h‖]
    have hsmall : (2 * ‖b‖ ^ 3 + 1) * ‖h‖ ≤ c := by
      have h1 : ‖h‖ ≤ c / (2 * ‖b‖ ^ 3 + 1) := le_of_lt (lt_of_lt_of_le hh_norm (min_le_right _ _))
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ‖b‖ ^ 3 + 1)).mp h1
    exact hbound.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg h))
  exact ⟨hhas, hhas.continuousAt⟩

/-- If `‖E - A‖ ≤ 1 / (2 * K)` with `‖A.symm‖ ≤ K`, then `A.symm.comp E` is a unit in `Y →L[ℝ] Y`
with inverse norm at most `2`. -/
lemma isUnit_symm_comp_and_norm_inv_le
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Y ≃L[ℝ] Z} {K : ℝ} (hK : 0 < K) (hA : ‖(A.symm : Z →L[ℝ] Y)‖ ≤ K)
    {E : Y →L[ℝ] Z} (hE : ‖E - A.toContinuousLinearMap‖ ≤ 1 / (2 * K)) :
    IsUnit ((A.symm : Z →L[ℝ] Y).comp E) ∧
      ‖Ring.inverse ((A.symm : Z →L[ℝ] Y).comp E)‖ ≤ 2 := by
  let S : Y →L[ℝ] Y := (A.symm : Z →L[ℝ] Y).comp (A.toContinuousLinearMap - E)
  have hS_norm : ‖S‖ ≤ 1 / 2 := by
    calc ‖S‖ ≤ ‖(A.symm : Z →L[ℝ] Y)‖ * ‖A.toContinuousLinearMap - E‖ := opNorm_comp_le _ _
      _ = ‖(A.symm : Z →L[ℝ] Y)‖ * ‖E - A.toContinuousLinearMap‖ := by rw [norm_sub_rev]
      _ ≤ K * (1 / (2 * K)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  have hcomp_eq : (A.symm : Z →L[ℝ] Y).comp E = 1 - S := by
    ext y
    simp only [S, comp_apply, sub_apply, one_apply, map_sub,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, sub_sub_cancel]
  have hu : IsUnit (1 - S) := by
    simpa [sub_eq_add_neg] using isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt hS_norm (by norm_num))
  rw [hcomp_eq]
  refine ⟨hu, ?_⟩
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq, Ring.inverse_unit]
  have hinv_id : (1 - S) * (↑u⁻¹ : Y →L[ℝ] Y) = 1 := by rw [← hu_eq]; exact Units.mul_inv u
  refine opNorm_le_bound _ (by norm_num) fun y => ?_
  have hmul : (↑u⁻¹ : Y →L[ℝ] Y) y - S ((↑u⁻¹ : Y →L[ℝ] Y) y) = y := by
    simpa [ContinuousLinearMap.mul_apply, sub_apply, one_apply] using
      congrArg (fun f : Y →L[ℝ] Y => f y) hinv_id
  have h1 : (↑u⁻¹ : Y →L[ℝ] Y) y = y + S ((↑u⁻¹ : Y →L[ℝ] Y) y) := eq_add_of_sub_eq hmul
  have h2 : ‖(↑u⁻¹ : Y →L[ℝ] Y) y‖ ≤ ‖y‖ + (1 / 2) * ‖(↑u⁻¹ : Y →L[ℝ] Y) y‖ := by
    calc ‖(↑u⁻¹ : Y →L[ℝ] Y) y‖ = ‖y + S ((↑u⁻¹ : Y →L[ℝ] Y) y)‖ := congrArg norm h1
      _ ≤ ‖y‖ + ‖S ((↑u⁻¹ : Y →L[ℝ] Y) y)‖ := norm_add_le _ _
      _ ≤ ‖y‖ + ‖S‖ * ‖(↑u⁻¹ : Y →L[ℝ] Y) y‖ := by gcongr; exact le_opNorm S _
      _ ≤ ‖y‖ + (1 / 2) * ‖(↑u⁻¹ : Y →L[ℝ] Y) y‖ := by gcongr
  linarith

end Helpers

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
