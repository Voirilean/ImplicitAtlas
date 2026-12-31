import Mathlib

/-!
# `C¹` Regularity of `Ring.inverse` in a Banach Algebra

Provides `contDiffOn_ring_inverse_one`: on any complete normed `ℝ`-algebra `A`,
`Ring.inverse : A → A` is `ContDiffOn ℝ 1` on the open set `{x : A | IsUnit x}`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open Set Metric Topology Filter
open scoped ContDiff

def invDerivCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (y : A) : A →L[ℝ] A :=
  -((ContinuousLinearMap.mul ℝ A y).comp ((ContinuousLinearMap.mul ℝ A).flip y))

theorem invDerivCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (y h : A) :
    invDerivCLM y h = -(y * h * y) := by
  simp [invDerivCLM, mul_assoc]

theorem continuous_invDerivCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] :
    Continuous (invDerivCLM (A := A)) := by
  unfold invDerivCLM
  have h1 : Continuous (fun y : A => ContinuousLinearMap.mul ℝ A y) :=
    (ContinuousLinearMap.mul ℝ A).continuous
  have h2 : Continuous (fun y : A => (ContinuousLinearMap.mul ℝ A).flip y) :=
    (ContinuousLinearMap.mul ℝ A).flip.continuous
  exact (((ContinuousLinearMap.compL ℝ A A A).continuous.comp h1).clm_apply h2).neg

theorem hasFDerivAt_ring_inverse {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u : A} (hu : IsUnit u) :
    HasFDerivAt Ring.inverse (invDerivCLM (Ring.inverse u)) u := by
  obtain ⟨u, rfl⟩ := hu
  set u' : A := (↑u⁻¹ : A) with hu'
  have hinv_u : Ring.inverse (u : A) = u' := Ring.inverse_unit u
  rw [hinv_u, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
  have hev_unit : ∀ᶠ h in 𝓝 (0 : A), IsUnit ((u : A) + h) := by
    have hcont : Continuous (fun h : A => (u : A) + h) := continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simp [u.isUnit]))
  let δ₁ : ℝ := (2 * (‖u'‖ + 1))⁻¹
  let M : ℝ := 2 * ‖u'‖ ^ 3 + 1
  have hδ₁ : 0 < δ₁ := by positivity
  have hM : 0 < M := by positivity
  filter_upwards [hev_unit, Metric.ball_mem_nhds (0 : A) (lt_min hδ₁ (div_pos hc hM))]
    with h hh_unit hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  obtain ⟨v, hv⟩ := hh_unit
  set v' : A := (↑v⁻¹ : A) with hv'
  have hv_inv : Ring.inverse ((u : A) + h) = v' := by rw [← hv, Ring.inverse_unit]
  have huv_mul : ((u : A) + h) * v' = 1 := by rw [← hv]; exact v.mul_inv
  have hu'u : u' * (u : A) = 1 := u.inv_mul
  have hdiff : v' - u' = -(u' * h * v') := by
    have h1 : v' + u' * h * v' = u' := by
      calc v' + u' * h * v' = u' * (((u : A) + h) * v') := by
            rw [add_mul, mul_add, ← mul_assoc, hu'u, one_mul, mul_assoc]
        _ = u' := by rw [huv_mul, mul_one]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h1, sub_self])
  have hprod_le : ‖u'‖ * ‖h‖ ≤ 1 / 2 := by
    have hpos : 0 < 2 * (‖u'‖ + 1) := by positivity
    have hlt : ‖h‖ < δ₁ := hh_ball.trans_le (min_le_left _ _)
    have h1 : ‖h‖ * (2 * (‖u'‖ + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hlt.le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h3 : ‖u'‖ * ‖h‖ ≤ (‖u'‖ + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    linarith
  have hv'_norm : ‖v'‖ ≤ 2 * ‖u'‖ := by
    have h1 : ‖v' - u'‖ ≤ (1 / 2 : ℝ) * ‖v'‖ := by
      rw [hdiff, norm_neg]
      calc ‖u' * h * v'‖ ≤ ‖u' * h‖ * ‖v'‖ := norm_mul_le _ _
        _ ≤ (‖u'‖ * ‖h‖) * ‖v'‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖v'‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    have h2 : ‖v'‖ ≤ ‖u'‖ + ‖v' - u'‖ := by simpa using norm_add_le u' (v' - u')
    linarith
  have hdiff_norm : ‖v' - u'‖ ≤ 2 * ‖u'‖ ^ 2 * ‖h‖ := by
    rw [hdiff, norm_neg]
    calc ‖u' * h * v'‖ ≤ ‖u' * h‖ * ‖v'‖ := norm_mul_le _ _
      _ ≤ (‖u'‖ * ‖h‖) * (2 * ‖u'‖) :=
        mul_le_mul (norm_mul_le _ _) hv'_norm (norm_nonneg _) (by positivity)
      _ = 2 * ‖u'‖ ^ 2 * ‖h‖ := by ring
  have hrem : v' - u' - invDerivCLM u' h = -(u' * h * (v' - u')) := by
    calc v' - u' - invDerivCLM u' h
        = -(u' * h * v') - -(u' * h * u') := by rw [hdiff, invDerivCLM_apply]
      _ = -(u' * h * v' - u' * h * u') := by abel
      _ = -(u' * h * (v' - u')) := by rw [← mul_sub]
  rw [hv_inv, hinv_u, hrem, norm_neg]
  have hh_lt2 : ‖h‖ ≤ c / M := hh_ball.le.trans (min_le_right _ _)
  calc ‖u' * h * (v' - u')‖
      ≤ ‖u' * h‖ * ‖v' - u'‖ := norm_mul_le _ _
    _ ≤ (‖u'‖ * ‖h‖) * (2 * ‖u'‖ ^ 2 * ‖h‖) :=
        mul_le_mul (norm_mul_le _ _) hdiff_norm (norm_nonneg _) (by positivity)
    _ = (2 * ‖u'‖ ^ 3) * ‖h‖ * ‖h‖ := by ring
    _ ≤ M * ‖h‖ * ‖h‖ := by gcongr; show 2 * ‖u'‖ ^ 3 ≤ 2 * ‖u'‖ ^ 3 + 1; linarith
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        have := mul_le_mul_of_nonneg_left hh_lt2 hM.le
        rwa [mul_div_cancel₀ _ hM.ne'] at this

theorem contDiffOn_ring_inverse_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : ContDiffOn ℝ 1 (Ring.inverse : A → A) {x : A | IsUnit x} := by
  have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
  have hcont : ContinuousOn (Ring.inverse : A → A) {x : A | IsUnit x} := fun x hx =>
    (hasFDerivAt_ring_inverse hx).continuousAt.continuousWithinAt
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun x hx => (hasFDerivAt_ring_inverse hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact (continuous_invDerivCLM.comp_continuousOn hcont).congr fun x hx =>
    (hasFDerivAt_ring_inverse hx).fderiv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
