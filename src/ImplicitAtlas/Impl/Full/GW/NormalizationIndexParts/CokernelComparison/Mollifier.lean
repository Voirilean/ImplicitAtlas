import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PlaneDbar

/-!
# Radial smooth mollifier on `PlaneCoord`

Provides a radial smooth bump mollifier `radMoll ε` on `PlaneCoord = EuclideanSpace ℝ (Fin 2)`
and measure preservation of `planeToC : PlaneCoord ≃L[ℝ] ℂ`.
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

/-! ### Measure preservation of `planeToC` -/

lemma planeToC_norm (x : PlaneCoord) : ‖planeToC x‖ = ‖x‖ := by
  have h1 : ‖planeToC x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [planeToC]; ring
  have h2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (planeToC x), norm_nonneg x]

lemma planeToC_symm_norm (z : ℂ) : ‖planeToC.symm z‖ = ‖z‖ := by
  simpa using (planeToC_norm (planeToC.symm z)).symm

def planeToCMeasEquiv : PlaneCoord ≃ᵐ ℂ := planeToC.toHomeomorph.toMeasurableEquiv

def equivRealProdMeasEquiv : ℂ ≃ᵐ ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv

lemma measurePreserving_planeToC : MeasurePreserving planeToCMeasEquiv volume volume := by
  have h := Complex.orthonormalBasisOneI.repr.symm.measurePreserving
  have heq : (Complex.orthonormalBasisOneI.repr.symm : PlaneCoord → ℂ) = planeToCMeasEquiv := by
    funext x
    apply Complex.ext <;>
      simp [planeToCMeasEquiv, planeToC, Complex.orthonormalBasisOneI]
  rwa [heq] at h

lemma measurePreserving_equivRealProd :
    MeasurePreserving equivRealProdMeasEquiv volume volume := by
  have h := (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).comp
      Complex.orthonormalBasisOneI.repr.measurePreserving)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) = equivRealProdMeasEquiv := by
    funext z; rfl
  rwa [heq] at h

/-! ### Radial smooth mollifier -/

def radBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def radRaw (x : PlaneCoord) : ℝ := radBump1D (‖x‖ ^ 2)

lemma radRaw_contDiff : ContDiff ℝ ∞ radRaw := by
  have hsq : ContDiff ℝ ∞ (fun x : PlaneCoord => ‖x‖ ^ 2) := by
    have : (fun x : PlaneCoord => ‖x‖ ^ 2) = fun x => (x 0) ^ 2 + (x 1) ^ 2 := by
      funext x; rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
    rw [this]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  exact radBump1D.contDiff.comp hsq

lemma radRaw_nonneg (x : PlaneCoord) : 0 ≤ radRaw x := radBump1D.nonneg

lemma radRaw_tsupport : tsupport radRaw ⊆ closedBall (0 : PlaneCoord) 1 := by
  refine closure_minimal (fun x hx => ?_) isClosed_ball
  rw [mem_closedBall_zero_iff]
  by_contra h
  push_neg at h
  have h1 : (1 / 2 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  exact hx (radBump1D.zero_of_le_dist
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; exact h1))

lemma radRaw_hasCompactSupport : HasCompactSupport radRaw :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((subset_tsupport _).trans radRaw_tsupport)

lemma radRaw_integral_pos : 0 < ∫ x : PlaneCoord, radRaw x := by
  have h0 : radRaw 0 ≠ 0 := by
    have h1 : radRaw 0 = 1 := by
      simpa [radRaw] using radBump1D.one_of_mem_closedBall (by simp [radBump1D])
    rw [h1]; exact one_ne_zero
  exact integral_pos_of_integrable_nonneg_nonzero radRaw_contDiff.continuous
    (radRaw_contDiff.continuous.integrable_of_hasCompactSupport radRaw_hasCompactSupport)
    radRaw_nonneg h0

/-- Normalized radial smooth mollifier supported in `closedBall 0 1`. -/
def radMoll0 (x : PlaneCoord) : ℝ := (∫ y : PlaneCoord, radRaw y)⁻¹ * radRaw x

/-- Rescaled radial smooth mollifier supported in `closedBall 0 ε`. -/
def radMoll (ε : ℝ) (x : PlaneCoord) : ℝ := ε⁻¹ ^ 2 * radMoll0 (ε⁻¹ • x)

/-- Radial profile of `radMoll ε`. -/
def radMollProf (ε r : ℝ) : ℝ :=
  ε⁻¹ ^ 2 * (∫ y : PlaneCoord, radRaw y)⁻¹ * radBump1D ((ε⁻¹ * r) ^ 2)

lemma radMoll_eq_prof {ε : ℝ} (hε : 0 < ε) (x : PlaneCoord) :
    radMoll ε x = radMollProf ε ‖x‖ := by
  simp only [radMoll, radMoll0, radRaw, radMollProf, norm_smul, norm_inv,
    Real.norm_of_nonneg hε.le]
  ring

lemma radMollProf_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : ε < r) : radMollProf ε r = 0 := by
  have h1 : (1 / 2 : ℝ) ≤ (ε⁻¹ * r) ^ 2 := by
    have : 1 < ε⁻¹ * r := by rwa [one_lt_inv_mul₀ hε]
    nlinarith
  simp [radMollProf, radBump1D.zero_of_le_dist
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; exact h1)]

lemma radMoll_radial (ε : ℝ) {x y : PlaneCoord} (h : ‖x‖ = ‖y‖) :
    radMoll ε x = radMoll ε y := by
  simp only [radMoll, radMoll0, radRaw, norm_smul, h]

lemma radMoll_symm (ε : ℝ) (x : PlaneCoord) : radMoll ε (-x) = radMoll ε x :=
  radMoll_radial ε (norm_neg x)

lemma radMoll_nonneg (ε : ℝ) (x : PlaneCoord) : 0 ≤ radMoll ε x :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr radRaw_integral_pos.le) (radRaw_nonneg _))

lemma radMoll_contDiff (ε : ℝ) : ContDiff ℝ ∞ (radMoll ε) :=
  contDiff_const.mul (contDiff_const.mul (radRaw_contDiff.comp (contDiff_const_smul ε⁻¹)))

lemma radMoll_tsupport {ε : ℝ} (hε : 0 < ε) : tsupport (radMoll ε) ⊆ closedBall 0 ε := by
  refine closure_minimal (fun x hx => ?_) isClosed_ball
  have h1 : ε⁻¹ • x ∈ tsupport radRaw :=
    subset_tsupport _ fun h0 => hx (by simp [radMoll, radMoll0, h0])
  have h2 := radRaw_tsupport h1
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
    inv_mul_le_iff₀ hε, mul_one] at h2
  rwa [mem_closedBall_zero_iff]

lemma radMoll_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (radMoll ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (radMoll_tsupport hε))

lemma radMoll_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (radMoll ε) volume :=
  (radMoll_contDiff ε).continuous.integrable_of_hasCompactSupport (radMoll_hasCompactSupport hε)

lemma radMoll_integral {ε : ℝ} (hε : 0 < ε) : ∫ x : PlaneCoord, radMoll ε x = 1 := by
  have h0 : ∫ x : PlaneCoord, radMoll0 x = 1 := by
    simp only [radMoll0, integral_mul_left]; exact inv_mul_cancel₀ radRaw_integral_pos.ne'
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure PlaneCoord) radMoll0 hε.le
  rw [h0, finrank_euclideanSpace_fin, smul_eq_mul, mul_one] at h
  simp only [radMoll, integral_mul_left, h]; field_simp

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
