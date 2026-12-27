import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Kernels
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Iterate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Beurling transform on compactly supported Hölder maps
-/

noncomputable section
open Set Metric Complex MeasureTheory Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {n : ℕ}

/-- The integrand of the singular integrals: `K ζ (w (z + ζ) - 1_{|ζ| < ρ} w z)`. -/
def sing (K : ℂ → ℂ) (w : ℂ → Cn n) (z : ℂ) (ρ : ℝ) (ζ : ℂ) : Cn n :=
  K ζ • (w (z + ζ) - (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ)

/-- The Beurling transform. -/
def beurling (w : ℂ → Cn n) (z : ℂ) : Cn n :=
  (-(Real.pi : ℂ)⁻¹) • ∫ ζ, sing (kker 0) w z 1 ζ

/-- A kernel dominated by `|ζ|⁻²` and odd under the quarter turn. -/
structure Ker (K : ℂ → ℂ) : Prop where
  meas : Measurable K
  le : ∀ z, ‖K z‖ ≤ ‖z‖⁻¹ ^ 2
  rot : ∀ z, K (I * z) = -K z

theorem measurable_mker (ε : ℝ) : Measurable (mker ε) :=
  (continuous_conj.measurable).div
    (measurable_ofReal.comp ((measurable_norm.pow_const 2).add_const _))

theorem ker_kker (ε : ℝ) : Ker (kker ε) :=
  ⟨(measurable_mker ε).pow_const 2, norm_kker_le ε, kker_mul_I ε⟩

/-- The quarter turn. -/
def rotI : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := I * z
  map_add' a b := mul_add _ _ _
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  invFun z := -I * z
  left_inv z := by
    show -I * (I * z) = z
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  right_inv z := by
    show I * (-I * z) = z
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  norm_map' z := by
    show ‖I * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_eq_abs, Complex.abs_I, one_mul]

theorem integral_eq_zero_of_rot {g : ℂ → Cn n} (h : ∀ z, g (I * z) = -g z) :
    ∫ z, g z = 0 := by
  have h1 : ∫ z, g (rotI z) = ∫ z, g z :=
    rotI.measurePreserving.integral_comp rotI.toHomeomorph.measurableEmbedding g
  have h2 : (fun z => g (rotI z)) = fun z => -g z := funext h
  rw [h2, integral_neg] at h1
  have h3 : (2:ℝ) • ∫ z, g z = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

theorem mem_ball_rot (ρ : ℝ) (z : ℂ) : I * z ∈ ball (0:ℂ) ρ ↔ z ∈ ball (0:ℂ) ρ := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_eq_abs I, Complex.abs_I,
    one_mul]

theorem integral_ker_ball {K : ℂ → ℂ} (hK : Ker K) (ρ : ℝ) (c : Cn n) :
    ∫ ζ, K ζ • (ball (0:ℂ) ρ).indicator (fun _ => c) ζ = 0 := by
  refine integral_eq_zero_of_rot fun z => ?_
  have e : (ball (0:ℂ) ρ).indicator (fun _ => c) (I * z) =
      (ball (0:ℂ) ρ).indicator (fun _ => c) z := by
    by_cases hz : z ∈ ball (0:ℂ) ρ
    · rw [indicator_of_mem hz, indicator_of_mem ((mem_ball_rot ρ z).2 hz)]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem (mt (mem_ball_rot ρ z).1 hz)]
  rw [e, hK.rot, neg_smul]

variable {β C R : ℝ} {w : ℂ → Cn n}

theorem Adm.continuous (h : Adm β w C R) : Continuous w := h.hol.continuous h.pos

theorem near_bound (h : Adm β w C R) {K : ℂ → ℂ} (hK : Ker K) (z ζ : ℂ) :
    ‖K ζ • (w (z + ζ) - w z)‖ ≤ C * ‖ζ‖ ^ (β - 2) := by
  have hC := h.hol.nonneg
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [add_zero, sub_self, smul_zero, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  rw [norm_smul]
  have h1 : ‖w (z + ζ) - w z‖ ≤ C * ‖ζ‖ ^ β := by
    have := h.hol.holder (z + ζ) z
    rwa [add_sub_cancel_left] at this
  refine (mul_le_mul (hK.le ζ) h1 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub hr, Real.rpow_two]
  field_simp

theorem indicator_rpow_nonneg (s : ℝ) (A : Set ℝ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ A.indicator (fun y => y ^ s) t :=
  indicator_apply_nonneg fun _ => Real.rpow_nonneg ht _

theorem integrable_sing (h : Adm β w C R) {K : ℂ → ℂ} (hK : Ker K) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (sing K w z ρ) := by
  have hC := h.hol.nonneg
  have hwc := h.continuous
  have hm : AEStronglyMeasurable (sing K w z ρ) volume :=
    hK.meas.aestronglyMeasurable.smul
      (((hwc.comp (continuous_const.add continuous_id)).aestronglyMeasurable).sub
        (aestronglyMeasurable_const.indicator measurableSet_ball))
  have hb1 : Integrable (fun ζ : ℂ => C * (Iio ρ).indicator (fun y => y ^ (β - 2)) ‖ζ‖) :=
    (near_rpow hρ (by linarith [h.pos])).1.const_mul C
  have hb2 : Integrable ((closedBall (0:ℂ) (R + ‖z‖)).indicator fun _ => C * ρ⁻¹ ^ 2) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  refine (hb1.add hb2).mono' hm (Eventually.of_forall fun ζ => ?_)
  have n1 : 0 ≤ C * (Iio ρ).indicator (fun y => y ^ (β - 2)) ‖ζ‖ :=
    mul_nonneg hC (indicator_rpow_nonneg _ _ _ (norm_nonneg _))
  have n2 : 0 ≤ (closedBall (0:ℂ) (R + ‖z‖)).indicator (fun _ => C * ρ⁻¹ ^ 2) ζ :=
    indicator_nonneg (fun _ _ => by positivity) _
  show ‖sing K w z ρ ζ‖ ≤ C * (Iio ρ).indicator (fun y => y ^ (β - 2)) ‖ζ‖ +
    (closedBall (0:ℂ) (R + ‖z‖)).indicator (fun _ => C * ρ⁻¹ ^ 2) ζ
  by_cases hζ : ζ ∈ ball (0:ℂ) ρ
  · have h1 : ‖ζ‖ ∈ Iio ρ := mem_ball_zero_iff.1 hζ
    rw [sing, indicator_of_mem hζ, indicator_of_mem h1]
    exact (near_bound h hK z ζ).trans (le_add_of_nonneg_right n2)
  · have h1 : ρ ≤ ‖ζ‖ := not_lt.1 fun h2 => hζ (mem_ball_zero_iff.2 h2)
    refine le_trans ?_ (le_add_of_nonneg_left n1)
    rw [sing, indicator_of_not_mem hζ, sub_zero]
    by_cases h2 : w (z + ζ) = 0
    · rw [h2, smul_zero, norm_zero]; exact n2
    have h3 : ‖z + ζ‖ ≤ R := not_lt.1 fun h4 => h2 (h.supp _ h4)
    have h4 : ζ ∈ closedBall (0:ℂ) (R + ‖z‖) := by
      rw [mem_closedBall_zero_iff]
      have := norm_sub_le (z + ζ) z
      rw [add_sub_cancel_left] at this
      linarith
    rw [indicator_of_mem h4, norm_smul, mul_comm C]
    refine mul_le_mul ((hK.le ζ).trans ?_) (h.hol.bound _) (norm_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ hρ h1) 2

theorem integral_sing_eq (h : Adm β w C R) {K : ℂ → ℂ} (hK : Ker K) (z : ℂ) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) : ∫ ζ, sing K w z ρ ζ = ∫ ζ, sing K w z σ ζ := by
  refine sub_eq_zero.1 ?_
  rw [← integral_sub (integrable_sing h hK z hρ) (integrable_sing h hK z hσ)]
  have e : (fun ζ => sing K w z ρ ζ - sing K w z σ ζ) = fun ζ =>
      K ζ • (ball (0:ℂ) σ).indicator (fun _ => w z) ζ -
        K ζ • (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ := by
    funext ζ
    simp only [sing, smul_sub]
    abel
  rw [e]
  refine integral_eq_zero_of_rot fun ζ => ?_
  have e2 : ∀ τ : ℝ, (ball (0:ℂ) τ).indicator (fun _ => w z) (I * ζ) =
      (ball (0:ℂ) τ).indicator (fun _ => w z) ζ := by
    intro τ
    by_cases hz : ζ ∈ ball (0:ℂ) τ
    · rw [indicator_of_mem hz, indicator_of_mem ((mem_ball_rot τ ζ).2 hz)]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem (mt (mem_ball_rot τ ζ).1 hz)]
  rw [e2, e2, hK.rot, neg_smul, neg_smul]
  abel

theorem beurling_eq (h : Adm β w C R) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    beurling w z = (-(Real.pi : ℂ)⁻¹) • ∫ ζ, sing (kker 0) w z ρ ζ := by
  rw [beurling, integral_sing_eq h (ker_kker 0) z one_pos hρ]

theorem norm_neg_pi_inv : ‖(-(Real.pi : ℂ)⁻¹)‖ = Real.pi⁻¹ := by
  rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem norm_neg_pi_inv_smul_le (x : Cn n) {M : ℝ} (hx : ‖x‖ ≤ Real.pi * M) :
    ‖(-(Real.pi : ℂ)⁻¹) • x‖ ≤ M := by
  rw [norm_smul, norm_neg_pi_inv, inv_mul_le_iff₀ Real.pi_pos]
  exact hx

/-- The integral of a map supported in a disc and bounded there. -/
theorem norm_integral_le_of_disc {g : ℂ → Cn n} {c : ℂ} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hg : ∀ ζ, ‖g ζ‖ ≤ (closedBall c r).indicator (fun _ => M) ζ) :
    ‖∫ ζ, g ζ‖ ≤ Real.pi * r ^ 2 * M := by
  have hi : Integrable ((closedBall c r).indicator fun _ => M) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hg)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_closedBall, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal,
    NNReal.coe_real_pi, smul_eq_mul]
  ring

theorem beurling_decay (h : Adm β w C R) (z : ℂ) (hz : 2 * R ≤ ‖z‖) :
    ‖beurling w z‖ ≤ 4 * C * R ^ 2 / ‖z‖ ^ 2 := by
  have hC := h.hol.nonneg
  have hR := h.one_le
  have hz0 : 0 < ‖z‖ := by linarith
  have hwz : w z = 0 := h.supp z (by linarith)
  refine norm_neg_pi_inv_smul_le _ ?_
  have hb : ∀ ζ, ‖sing (kker 0) w z 1 ζ‖ ≤
      (closedBall (-z) R).indicator (fun _ => 4 * C / ‖z‖ ^ 2) ζ := by
    intro ζ
    have e : (ball (0:ℂ) 1).indicator (fun _ => w z) ζ = 0 := by
      rw [hwz]; exact indicator_apply_eq_zero.2 fun _ => rfl
    rw [sing, e, sub_zero]
    by_cases h2 : w (z + ζ) = 0
    · rw [h2, smul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    have h3 : ‖z + ζ‖ ≤ R := not_lt.1 fun h4 => h2 (h.supp _ h4)
    have h4 : ζ ∈ closedBall (-z) R := by
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]; exact h3
    have h5 : ‖z‖ / 2 ≤ ‖ζ‖ := by
      have := norm_sub_le (z + ζ) ζ
      rw [add_sub_cancel_right] at this
      linarith
    rw [indicator_of_mem h4, norm_smul]
    refine (mul_le_mul (norm_kker_le 0 ζ) (h.hol.bound _) (norm_nonneg _)
      (by positivity)).trans ?_
    have h6 : ‖ζ‖⁻¹ ^ 2 ≤ (‖z‖ / 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ (by positivity) h5) 2
    refine (mul_le_mul_of_nonneg_right h6 hC).trans_eq ?_
    field_simp
    ring
  refine (norm_integral_le_of_disc (by linarith) (by positivity) hb).trans_eq ?_
  ring

/-- The supremum constant of the Beurling transform. -/
def supConst (β R : ℝ) : ℝ := 2 * (4 * R) ^ β / β + 1

theorem one_le_supConst {β R : ℝ} (hβ : 0 < β) (hR : 1 ≤ R) : 1 ≤ supConst β R := by
  have : 0 ≤ 2 * (4 * R) ^ β / β :=
    div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg (by linarith) _)) hβ.le
  unfold supConst
  linarith

theorem beurling_sup (h : Adm β w C R) (z : ℂ) : ‖beurling w z‖ ≤ supConst β R * C := by
  have hC := h.hol.nonneg
  have hR := h.one_le
  have hβ := h.pos
  have hS := one_le_supConst hβ hR
  by_cases hz : 2 * R ≤ ‖z‖
  · refine (beurling_decay h z hz).trans ?_
    have h1 : 4 * C * R ^ 2 / ‖z‖ ^ 2 ≤ C := by
      rw [div_le_iff₀ (by have := h.one_le; nlinarith)]
      have h2 : 4 * R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
      calc 4 * C * R ^ 2 = C * (4 * R ^ 2) := by ring
        _ ≤ C * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h2 hC
    exact h1.trans (le_mul_of_one_le_left hC hS)
  have hz' : ‖z‖ < 2 * R := not_le.1 hz
  have h4R : 0 < 4 * R := by linarith
  rw [beurling_eq h z h4R]
  refine norm_neg_pi_inv_smul_le _ ?_
  have hint := near_rpow (r := 4 * R) (s := β - 2) h4R (by linarith)
  have hb : ∀ ζ, ‖sing (kker 0) w z (4 * R) ζ‖ ≤
      C * (Iio (4 * R)).indicator (fun y => y ^ (β - 2)) ‖ζ‖ := by
    intro ζ
    by_cases hζ : ζ ∈ ball (0:ℂ) (4 * R)
    · have h1 : ‖ζ‖ ∈ Iio (4 * R) := mem_ball_zero_iff.1 hζ
      rw [sing, indicator_of_mem hζ, indicator_of_mem h1]
      exact near_bound h (ker_kker 0) z ζ
    · have h1 : 4 * R ≤ ‖ζ‖ := not_lt.1 fun h2 => hζ (mem_ball_zero_iff.2 h2)
      have h2 : w (z + ζ) = 0 := by
        refine h.supp _ ?_
        have := norm_sub_le (z + ζ) z
        rw [add_sub_cancel_left] at this
        linarith
      rw [sing, indicator_of_not_mem hζ, h2, sub_zero, smul_zero, norm_zero]
      exact mul_nonneg hC (indicator_rpow_nonneg _ _ _ (norm_nonneg _))
  refine (norm_integral_le_of_norm_le (hint.1.const_mul C) (Eventually.of_forall hb)).trans ?_
  rw [integral_mul_left, hint.2, show β - 2 + 2 = β by ring]
  have h1 : 2 * (4 * R) ^ β / β ≤ supConst β R := le_add_of_nonneg_right zero_le_one
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hC)
    Real.pi_pos.le)
  ring

/-- The regularisation error. -/
theorem norm_integral_sing_sub_le (h : Adm β w C R) (z : ℂ) {ρ ε : ℝ} (hρ : R + ‖z‖ < ρ)
    (hε : 0 < ε) :
    ‖(∫ ζ, sing (kker 0) w z ρ ζ) - ∫ ζ, sing (kker ε) w z ρ ζ‖ ≤
      C * (4 * Real.pi / β + 4 * Real.pi / (2 - β)) * ε ^ β := by
  have hC := h.hol.nonneg
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hρ0 : 0 < ρ := by
    have := h.one_le
    linarith [norm_nonneg z]
  rw [← integral_sub (integrable_sing h (ker_kker 0) z hρ0) (integrable_sing h (ker_kker ε) z hρ0)]
  have hnear := near_rpow (r := 2 * ε) (s := β - 2) (by positivity) (by linarith)
  have hfar := far_rpow (r := ε) (s := β - 4) hε (by linarith)
  set G : ℂ → ℝ := fun ζ => C * (Iio (2 * ε)).indicator (fun y => y ^ (β - 2)) ‖ζ‖ +
    C * (2 * ε ^ 2) * (Ioi ε).indicator (fun y => y ^ (β - 4)) ‖ζ‖ with hG
  have hGi : Integrable G := (hnear.1.const_mul C).add (hfar.1.const_mul _)
  have hG0 : ∀ ζ, 0 ≤ G ζ := fun ζ =>
    add_nonneg (mul_nonneg hC (indicator_rpow_nonneg _ _ _ (norm_nonneg _)))
      (mul_nonneg (by positivity) (indicator_rpow_nonneg _ _ _ (norm_nonneg _)))
  have hb : ∀ ζ, ‖sing (kker 0) w z ρ ζ - sing (kker ε) w z ρ ζ‖ ≤ G ζ := by
    intro ζ
    have e : sing (kker 0) w z ρ ζ - sing (kker ε) w z ρ ζ = (kker 0 ζ - kker ε ζ) •
        (w (z + ζ) - (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ) := by
      simp only [sing, sub_smul]
    rw [e]
    by_cases hζ : ζ ∈ ball (0:ℂ) ρ
    swap
    · have h1 : ρ ≤ ‖ζ‖ := not_lt.1 fun h2 => hζ (mem_ball_zero_iff.2 h2)
      have h2 : w (z + ζ) = 0 := by
        refine h.supp _ ?_
        have := norm_sub_le (z + ζ) z
        rw [add_sub_cancel_left] at this
        linarith
      rw [indicator_of_not_mem hζ, h2, sub_zero, smul_zero, norm_zero]
      exact hG0 ζ
    rw [indicator_of_mem hζ, norm_smul]
    have h1 : ‖w (z + ζ) - w z‖ ≤ C * ‖ζ‖ ^ β := by
      have := h.hol.holder (z + ζ) z
      rwa [add_sub_cancel_left] at this
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [add_zero, sub_self, norm_zero, mul_zero]; exact hG0 _
    have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hk := norm_kker_sub_zero_le ε ζ
    by_cases h2 : ‖ζ‖ < 2 * ε
    · have h3 : ‖ζ‖ ∈ Iio (2 * ε) := h2
      have h4 : ‖kker 0 ζ - kker ε ζ‖ * ‖w (z + ζ) - w z‖ ≤ C * ‖ζ‖ ^ (β - 2) := by
        refine (mul_le_mul hk.1 h1 (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [Real.rpow_sub hr, Real.rpow_two]
        field_simp
      refine h4.trans ?_
      simp only [hG, indicator_of_mem h3]
      exact le_add_of_nonneg_right
        (mul_nonneg (by positivity) (indicator_rpow_nonneg _ _ _ (norm_nonneg _)))
    · have h3 : ‖ζ‖ ∈ Ioi ε := show ε < ‖ζ‖ by linarith [not_lt.1 h2]
      have h4 : ‖kker 0 ζ - kker ε ζ‖ * ‖w (z + ζ) - w z‖ ≤ C * (2 * ε ^ 2) * ‖ζ‖ ^ (β - 4) := by
        refine (mul_le_mul hk.2 h1 (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [Real.rpow_sub hr, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp
        ring
      refine h4.trans ?_
      simp only [hG, indicator_of_mem h3]
      exact le_add_of_nonneg_left (mul_nonneg hC (indicator_rpow_nonneg _ _ _ (norm_nonneg _)))
  refine (norm_integral_le_of_norm_le hGi (Eventually.of_forall hb)).trans ?_
  rw [hG, integral_add (hnear.1.const_mul C) (hfar.1.const_mul _), integral_mul_left,
    integral_mul_left, hnear.2, hfar.2, show β - 2 + 2 = β by ring,
    show β - 4 + 2 = β - 2 by ring]
  have h2β : 0 < 2 - β := by linarith
  have e1 : -(ε ^ (β - 2)) / (β - 2) = ε ^ (β - 2) / (2 - β) := by
    rw [show β - 2 = -(2 - β) by ring, neg_div_neg_eq]
  have e2 : (2 * ε ^ 2) * ε ^ (β - 2) = 2 * ε ^ β := by
    rw [Real.rpow_sub hε, Real.rpow_two]
    field_simp
    ring
  have e3 : (2 * ε) ^ β ≤ 2 * ε ^ β := by
    rw [Real.mul_rpow two_pos.le hε.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _)
    calc (2:ℝ) ^ β ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hβ1.le
      _ = 2 := Real.rpow_one _
  have e4 : C * (2 * ε ^ 2) * (2 * Real.pi * (ε ^ (β - 2) / (2 - β))) =
      C * (4 * Real.pi / (2 - β)) * ε ^ β := by
    calc C * (2 * ε ^ 2) * (2 * Real.pi * (ε ^ (β - 2) / (2 - β)))
        = C * (2 * Real.pi / (2 - β)) * ((2 * ε ^ 2) * ε ^ (β - 2)) := by ring
      _ = C * (4 * Real.pi / (2 - β)) * ε ^ β := by rw [e2]; ring
  have e5 : C * (2 * Real.pi * ((2 * ε) ^ β / β)) ≤ C * (4 * Real.pi / β) * ε ^ β := by
    have h1 : (2 * ε) ^ β / β ≤ 2 * ε ^ β / β := div_le_div_of_nonneg_right e3 hβ.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
      (by positivity : (0:ℝ) ≤ 2 * Real.pi)) hC
    refine h2.trans_eq ?_
    ring
  rw [e1, e4]
  refine (add_le_add_right e5 _).trans_eq ?_
  ring

theorem integrable_kker_comp (h : Adm β w C R) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun ζ => kker ε ζ • w (z + ζ)) := by
  have hC := h.hol.nonneg
  have hb : Integrable ((closedBall (-z) R).indicator fun _ => (2 / ε) ^ 2 * C) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  refine hb.mono' ((ker_kker ε).meas.aestronglyMeasurable.smul
    (h.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun ζ => ?_)
  show ‖kker ε ζ • w (z + ζ)‖ ≤ _
  by_cases h2 : w (z + ζ) = 0
  · rw [h2, smul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have h3 : ‖z + ζ‖ ≤ R := not_lt.1 fun h4 => h2 (h.supp _ h4)
  have h4 : ζ ∈ closedBall (-z) R := by
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]; exact h3
  rw [indicator_of_mem h4, norm_smul, kker, norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (h.hol.bound _) (norm_nonneg _)
    (by positivity)
  refine (norm_mker_le hε ζ).trans (div_le_div_of_nonneg_left two_pos.le hε ?_)
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem integral_sing_reg (h : Adm β w C R) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (z : ℂ) :
    ∫ ζ, sing (kker ε) w z ρ ζ = ∫ ζ, kker ε ζ • w (z + ζ) := by
  have h1 := integrable_kker_comp h hε z
  have h2 : Integrable (fun ζ => kker ε ζ • (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ) := by
    have e : (fun ζ => kker ε ζ • (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ) =
        fun ζ => kker ε ζ • w (z + ζ) - sing (kker ε) w z ρ ζ := by
      funext ζ
      simp only [sing, smul_sub, sub_sub_cancel]
    rw [e]
    exact h1.sub (integrable_sing h (ker_kker ε) z hρ)
  have e : sing (kker ε) w z ρ = fun ζ => kker ε ζ • w (z + ζ) -
      kker ε ζ • (ball (0:ℂ) ρ).indicator (fun _ => w z) ζ := by
    funext ζ
    simp only [sing, smul_sub]
  rw [e, integral_sub h1 h2, integral_ker_ball (ker_kker ε), sub_zero]

/-- The regularised transform is Hölder at scale `ε`. -/
theorem norm_reg_sub_le (h : Adm β w C R) {ε : ℝ} (hε : 0 < ε) (z k : ℂ) (hk : ‖k‖ ≤ ε) :
    ‖(∫ ζ, kker ε ζ • w (z + ζ)) - ∫ ζ, kker ε ζ • w (z + k + ζ)‖ ≤
      48 * C * (8 * Real.pi + 2 * Real.pi / (1 - β)) * ‖k‖ * ε ^ (β - 1) := by
  have hC := h.hol.nonneg
  have hβ := h.pos
  have hβ1 := h.lt_one
  have i1 := integrable_kker_comp h hε z
  have i2 : Integrable (fun a => kker ε (a - k) • w (z + a)) := by
    have := (integrable_kker_comp h hε (z + k)).comp_sub_right k
    have e : (fun a => kker ε (a - k) • w (z + a)) =
        fun a => kker ε (a - k) • w (z + k + (a - k)) := by
      funext a
      rw [show z + k + (a - k) = z + a by ring]
    rw [e]
    exact this
  have e2 : ∫ ζ, kker ε ζ • w (z + k + ζ) = ∫ a, kker ε (a - k) • w (z + a) := by
    rw [← integral_sub_right_eq_self (fun ζ => kker ε ζ • w (z + k + ζ)) k]
    congr 1
    funext a
    rw [show z + k + (a - k) = z + a by ring]
  rw [e2, ← integral_sub i1 i2]
  set D : ℂ → ℂ := fun a => kker ε a - kker ε (a - k) with hD
  have hDb : ∀ a, ‖D a‖ ≤ 48 * ‖k‖ / (‖a‖ + ε) ^ 3 := fun a => norm_kker_sub_le hε a k hk
  have hnear := near_rpow (r := 2 * ε) (s := 0) (by positivity) (by norm_num)
  have hfar := far_rpow (r := ε) (s := β - 3) hε (by linarith)
  set M := 48 * ‖k‖ * C with hM
  have hM0 : 0 ≤ M := by positivity
  set G : ℂ → ℝ := fun a => M * ((2 * ε) ^ β / ε ^ 3) *
      (Iio (2 * ε)).indicator (fun y => y ^ (0:ℝ)) ‖a‖ +
    M * (Ioi ε).indicator (fun y => y ^ (β - 3)) ‖a‖ with hG
  have hGi : Integrable G := (hnear.1.const_mul _).add (hfar.1.const_mul _)
  have hb : ∀ a, ‖D a • (w (z + a) - w z)‖ ≤ G a := by
    intro a
    have h1 : ‖w (z + a) - w z‖ ≤ C * ‖a‖ ^ β := by
      have := h.hol.holder (z + a) z
      rwa [add_sub_cancel_left] at this
    have h2 : ‖D a • (w (z + a) - w z)‖ ≤ M * (‖a‖ ^ β / (‖a‖ + ε) ^ 3) := by
      rw [norm_smul]
      refine (mul_le_mul (hDb a) h1 (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hM]; ring
    refine h2.trans ?_
    have n1 : 0 ≤ M * ((2 * ε) ^ β / ε ^ 3) *
        (Iio (2 * ε)).indicator (fun y => y ^ (0:ℝ)) ‖a‖ :=
      mul_nonneg (mul_nonneg hM0 (div_nonneg (Real.rpow_nonneg (by positivity) _)
        (by positivity))) (indicator_rpow_nonneg _ _ _ (norm_nonneg _))
    have n2 : 0 ≤ M * (Ioi ε).indicator (fun y => y ^ (β - 3)) ‖a‖ :=
      mul_nonneg hM0 (indicator_rpow_nonneg _ _ _ (norm_nonneg _))
    by_cases h3 : ‖a‖ < 2 * ε
    · have h4 : ‖a‖ ∈ Iio (2 * ε) := h3
      have h5 : ‖a‖ ^ β / (‖a‖ + ε) ^ 3 ≤ (2 * ε) ^ β / ε ^ 3 :=
        div_le_div₀ (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_rpow (norm_nonneg _) h3.le hβ.le) (by positivity)
          (pow_le_pow_left₀ hε.le (le_add_of_nonneg_left (norm_nonneg _)) 3)
      refine (mul_le_mul_of_nonneg_left h5 hM0).trans ?_
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right n2)
      rw [indicator_of_mem h4, Real.rpow_zero, mul_one]
    · have h4 : ‖a‖ ∈ Ioi ε := show ε < ‖a‖ by linarith [not_lt.1 h3]
      have hr : 0 < ‖a‖ := lt_trans hε h4
      have h5 : ‖a‖ ^ β / (‖a‖ + ε) ^ 3 ≤ ‖a‖ ^ (β - 3) := by
        rw [Real.rpow_sub hr, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) (by positivity)
          (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hε.le) 3)
      refine (mul_le_mul_of_nonneg_left h5 hM0).trans ?_
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left n1)
      rw [indicator_of_mem h4]
  have hDw : Integrable (fun a => D a • (w (z + a) - w z)) :=
    hGi.mono' ((((ker_kker ε).meas.sub ((ker_kker ε).meas.comp (measurable_id.sub_const k)))
      ).aestronglyMeasurable.smul ((h.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable) (Eventually.of_forall hb)
  have hD0 : ∫ a, D a • w z = 0 := by
    have h1 : ∫ a, D (k - a) • w z = ∫ a, D a • w z :=
      integral_sub_left_eq_self (fun a => D a • w z) volume k
    have h2 : (fun a => D (k - a) • w z) = fun a => -(D a • w z) := by
      funext a
      have e1 : kker ε (k - a) = kker ε (a - k) := by rw [← kker_neg, neg_sub]
      have e2 : kker ε (k - a - k) = kker ε a := by
        rw [show k - a - k = -a by ring, kker_neg]
      simp only [hD, e1, e2]
      rw [← neg_smul, neg_sub]
    rw [h2, integral_neg] at h1
    have h3 : (2:ℝ) • ∫ a, D a • w z = 0 := by
      rw [two_smul]
      nth_rw 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have e3 : (fun a => kker ε a • w (z + a) - kker ε (a - k) • w (z + a)) =
      fun a => D a • (w (z + a) - w z) + D a • w z := by
    funext a
    rw [← smul_add, sub_add_cancel]
    simp only [hD, sub_smul]
  have hDc : Integrable (fun a => D a • w z) := by
    have e : (fun a => D a • w z) =
        fun a => (kker ε a • w (z + a) - kker ε (a - k) • w (z + a)) -
          D a • (w (z + a) - w z) := by
      funext a
      simp only [hD, smul_sub, sub_smul]
      abel
    rw [e]
    exact (i1.sub i2).sub hDw
  rw [e3, integral_add hDw hDc, hD0, add_zero]
  refine (norm_integral_le_of_norm_le hGi (Eventually.of_forall hb)).trans ?_
  rw [hG, integral_add (hnear.1.const_mul _) (hfar.1.const_mul _), integral_mul_left,
    integral_mul_left, hnear.2, hfar.2, show (0:ℝ) + 2 = 2 by norm_num,
    show β - 3 + 2 = β - 1 by ring]
  have h1β : 0 < 1 - β := by linarith
  have e1 : -(ε ^ (β - 1)) / (β - 1) = ε ^ (β - 1) / (1 - β) := by
    rw [show β - 1 = -(1 - β) by ring, neg_div_neg_eq]
  have e4 : (2 * ε) ^ β ≤ 2 * ε ^ β := by
    rw [Real.mul_rpow two_pos.le hε.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _)
    calc (2:ℝ) ^ β ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hβ1.le
      _ = 2 := Real.rpow_one _
  have e5 : (2 * ε) ^ β / ε ^ 3 * (2 * Real.pi * ((2 * ε) ^ (2:ℝ) / 2)) ≤
      8 * Real.pi * ε ^ (β - 1) := by
    have h1 : (2 * ε) ^ β / ε ^ 3 * (2 * Real.pi * ((2 * ε) ^ (2:ℝ) / 2)) ≤
        2 * ε ^ β / ε ^ 3 * (2 * Real.pi * ((2 * ε) ^ (2:ℝ) / 2)) := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e4 (by positivity)) ?_
      have : 0 ≤ (2 * ε) ^ (2:ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    refine h1.trans_eq ?_
    rw [Real.rpow_two, Real.rpow_sub hε, Real.rpow_one]
    field_simp
    ring
  rw [e1]
  have h6 := mul_le_mul_of_nonneg_left e5 hM0
  calc M * ((2 * ε) ^ β / ε ^ 3) * (2 * Real.pi * ((2 * ε) ^ (2:ℝ) / 2)) +
        M * (2 * Real.pi * (ε ^ (β - 1) / (1 - β)))
      = M * ((2 * ε) ^ β / ε ^ 3 * (2 * Real.pi * ((2 * ε) ^ (2:ℝ) / 2))) +
        M * (2 * Real.pi * (ε ^ (β - 1) / (1 - β))) := by ring
    _ ≤ M * (8 * Real.pi * ε ^ (β - 1)) + M * (2 * Real.pi * (ε ^ (β - 1) / (1 - β))) :=
        add_le_add_right h6 _
    _ = 48 * C * (8 * Real.pi + 2 * Real.pi / (1 - β)) * ‖k‖ * ε ^ (β - 1) := by
        rw [hM]; ring

/-- The Hölder constant of the Beurling transform. -/
def holConst (β R : ℝ) : ℝ :=
  2 * supConst β R + Real.pi⁻¹ * (2 * (4 * Real.pi / β + 4 * Real.pi / (2 - β)) +
    48 * (8 * Real.pi + 2 * Real.pi / (1 - β)))

theorem holBd_beurling (h : Adm β w C R) : HolBd β (beurling w) (holConst β R * C) := by
  have hC := h.hol.nonneg
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hR := h.one_le
  have hS := one_le_supConst hβ hR
  have h2β : 0 < 2 - β := by linarith
  have h1β : 0 < 1 - β := by linarith
  set A := 4 * Real.pi / β + 4 * Real.pi / (2 - β) with hA
  set B := 8 * Real.pi + 2 * Real.pi / (1 - β) with hB
  have hA0 : 0 ≤ A := by
    have := Real.pi_pos
    positivity
  have hB0 : 0 ≤ B := by
    have := Real.pi_pos
    positivity
  set P := Real.pi⁻¹ * (2 * A + 48 * B) with hP
  have hP0 : 0 ≤ P := by
    have := Real.pi_pos
    positivity
  have hH : holConst β R = 2 * supConst β R + P := rfl
  have hHs : supConst β R ≤ holConst β R := by rw [hH]; linarith
  refine ⟨mul_nonneg (by linarith) hC, fun z => ?_, fun z z' => ?_⟩
  · exact (beurling_sup h z).trans (mul_le_mul_of_nonneg_right hHs hC)
  set k := z' - z with hk
  have hzk : z' = z + k := by rw [hk]; ring
  have hnk : ‖z - z'‖ = ‖k‖ := by rw [hk, norm_sub_rev]
  rcases eq_or_lt_of_le (norm_nonneg k) with h0 | h0
  · have : z' = z := by
      rw [hzk, norm_eq_zero.1 h0.symm, add_zero]
    rw [this, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hC) (Real.rpow_nonneg (norm_nonneg _) _)
  set δ := ‖k‖ with hδ
  set ρ := R + ‖z‖ + ‖z'‖ + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 : R + ‖z‖ < ρ := by rw [hρ]; linarith [norm_nonneg z']
  have h2 : R + ‖z'‖ < ρ := by rw [hρ]; linarith [norm_nonneg z]
  have e1 := norm_integral_sing_sub_le h z h1 h0
  have e2 := norm_integral_sing_sub_le h z' h2 h0
  have e3 := norm_reg_sub_le h h0 z k le_rfl
  rw [← hzk] at e3
  rw [integral_sing_reg h h0 hρ0 z] at e1
  rw [integral_sing_reg h h0 hρ0 z'] at e2
  have e4 : δ * δ ^ (β - 1) = δ ^ β := by
    rw [Real.rpow_sub h0, Real.rpow_one]
    field_simp
  have e5 : ‖(∫ ζ, sing (kker 0) w z ρ ζ) - ∫ ζ, sing (kker 0) w z' ρ ζ‖ ≤
      C * (2 * A + 48 * B) * δ ^ β := by
    set a := ∫ ζ, sing (kker 0) w z ρ ζ
    set b := ∫ ζ, sing (kker 0) w z' ρ ζ
    set c := ∫ ζ, kker δ ζ • w (z + ζ)
    set d := ∫ ζ, kker δ ζ • w (z' + ζ)
    have e : a - b = (a - c) + (c - d) - (b - d) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e3)) e2).trans_eq ?_
    rw [show 48 * C * B * δ * δ ^ (β - 1) = 48 * C * B * (δ * δ ^ (β - 1)) by ring, e4]
    ring
  rw [beurling_eq h z hρ0, beurling_eq h z' hρ0, ← smul_sub, hnk]
  refine norm_neg_pi_inv_smul_le _ (e5.trans ?_)
  have hδβ : 0 ≤ δ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  have h3 : 2 * A + 48 * B = Real.pi * P := by
    rw [hP, mul_inv_cancel_left₀ Real.pi_pos.ne']
  rw [h3]
  have h4 : P ≤ holConst β R := by rw [hH]; linarith
  have h5 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hC) Real.pi_pos.le) hδβ
  refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring

theorem beurling_shift (h z : ℂ) :
    beurling (fun x => w (x + h)) z = beurling w (z + h) := by
  have e : sing (kker 0) (fun x => w (x + h)) z 1 = sing (kker 0) w (z + h) 1 := by
    funext ζ
    simp only [sing, add_right_comm z ζ h]
  rw [beurling, beurling, e]

theorem beurling_smul (c : ℝ) (z : ℂ) :
    beurling (fun x => c • w x) z = c • beurling w z := by
  have e : sing (kker 0) (fun x => c • w x) z 1 = fun ζ => c • sing (kker 0) w z 1 ζ := by
    funext ζ
    simp only [sing]
    have h1 : (ball (0:ℂ) 1).indicator (fun _ => c • w z) ζ =
        c • (ball (0:ℂ) 1).indicator (fun _ => w z) ζ :=
      indicator_const_smul_apply (ball (0:ℂ) 1) c (fun _ => w z) ζ
    rw [h1, ← smul_sub, smul_comm]
  rw [beurling, beurling, e, integral_smul, smul_comm]

theorem beurling_sub {w₁ w₂ : ℂ → Cn n} {C₁ C₂ : ℝ} (h1 : Adm β w₁ C₁ R) (h2 : Adm β w₂ C₂ R)
    (z : ℂ) : beurling (fun x => w₁ x - w₂ x) z = beurling w₁ z - beurling w₂ z := by
  have e : sing (kker 0) (fun x => w₁ x - w₂ x) z 1 =
      fun ζ => sing (kker 0) w₁ z 1 ζ - sing (kker 0) w₂ z 1 ζ := by
    funext ζ
    simp only [sing]
    have h3 : (ball (0:ℂ) 1).indicator (fun _ => w₁ z - w₂ z) ζ =
        (ball (0:ℂ) 1).indicator (fun _ => w₁ z) ζ -
          (ball (0:ℂ) 1).indicator (fun _ => w₂ z) ζ :=
      congrFun (indicator_sub (ball (0:ℂ) 1) (fun _ => w₁ z) (fun _ => w₂ z)) ζ
    rw [h3, ← smul_sub]
    congr 1
    abel
  rw [beurling, beurling, beurling, e, integral_sub (integrable_sing h1 (ker_kker 0) z one_pos)
    (integrable_sing h2 (ker_kker 0) z one_pos), smul_sub]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
