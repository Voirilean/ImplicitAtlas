import Mathlib
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface

/-! Pointwise differential inequalities for `‖u - p‖²` along a holomorphic map in a chart. -/

noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Local

open ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Surface

section Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bessel2 (w a b : H) (hab : ⟪a, b⟫ = 0) (hn : ‖b‖ = ‖a‖) :
    ⟪w, a⟫ ^ 2 + ⟪w, b⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [← norm_eq_zero, hn, ha, norm_zero]
    simp [ha, hb]
  have hpos : 0 < ‖a‖ ^ 2 := by
    have := norm_pos_iff.2 ha
    positivity
  set n := ‖a‖ ^ 2 with hnn
  set p := ⟪w, a⟫ with hp
  set q := ⟪w, b⟫ with hq
  have haa : ⟪a, a⟫ = n := real_inner_self_eq_norm_sq a
  have hbb : ⟪b, b⟫ = n := by rw [real_inner_self_eq_norm_sq, hn]
  have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have haw : ⟪a, w⟫ = p := real_inner_comm _ _
  have hbw : ⟪b, w⟫ = q := real_inner_comm _ _
  have h0 : 0 ≤ ⟪n • w - p • a - q • b, n • w - p • a - q • b⟫ := real_inner_self_nonneg
  have h1 : ⟪n • w - p • a - q • b, n • w - p • a - q • b⟫ =
      n * (n * ‖w‖ ^ 2 - (p ^ 2 + q ^ 2)) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, hww, hab, hba, haw, hbw, ← hp, ← hq]
    ring
  rw [h1] at h0
  have h2 : 0 ≤ n * ‖w‖ ^ 2 - (p ^ 2 + q ^ 2) := nonneg_of_mul_nonneg_right h0 hpos
  linarith

theorem pointwise (w a b d η Ra : H) (C : ℝ) (hC : 0 ≤ C) (hR : ‖Ra‖ = ‖a‖)
    (hRo : ⟪a, Ra⟫ = 0) (hb : b = Ra + η) (hη : ‖η‖ ≤ C * ‖w‖ * ‖a‖)
    (hd : ‖d‖ ≤ C * ‖a‖ ^ 2) (hsmall : C * ‖w‖ ≤ 1 / 2) :
    (4 - 8 * C * ‖w‖) * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) ≤
        2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * ⟪w, d⟫ ∧
      (2 * ⟪w, a⟫) ^ 2 + (2 * ⟪w, b⟫) ^ 2 ≤
        4 * ‖w‖ ^ 2 * (1 + 8 * C * ‖w‖) * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) := by
  set x := C * ‖w‖ with hx
  have hx0 : 0 ≤ x := mul_nonneg hC (norm_nonneg _)
  have h8 : 8 * C * ‖w‖ = 8 * x := by rw [hx]; ring
  rw [h8]
  set e := (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 with he
  have he0 : 0 ≤ e := by positivity
  have hbn : (1 - x) * ‖a‖ ≤ ‖b‖ := by
    have h1 : ‖Ra‖ ≤ ‖b‖ + ‖η‖ := by
      have : Ra = b - η := by rw [hb]; abel
      rw [this]
      exact norm_sub_le _ _
    rw [hR] at h1
    nlinarith
  have hb2 : (1 - 2 * x) * ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    have h0 : 0 ≤ (1 - x) * ‖a‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have := pow_le_pow_left₀ h0 hbn 2
    nlinarith [sq_nonneg (x * ‖a‖)]
  have hae : ‖a‖ ^ 2 ≤ (1 + 2 * x) * e := by
    have h1 : (1 - x) * ‖a‖ ^ 2 ≤ e := by rw [he]; linarith
    have h2 : (1 + 2 * x) * ((1 - x) * ‖a‖ ^ 2) ≤ (1 + 2 * x) * e :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ x * (1 - 2 * x) * ‖a‖ ^ 2 :=
      mul_nonneg (mul_nonneg hx0 (by linarith)) (sq_nonneg _)
    nlinarith
  have hae2 : ‖a‖ ^ 2 ≤ 2 * e :=
    hae.trans (mul_le_mul_of_nonneg_right (by linarith) he0)
  constructor
  · have h1 : |⟪w, d⟫| ≤ x * ‖a‖ ^ 2 := by
      refine (abs_real_inner_le_norm w d).trans ?_
      calc ‖w‖ * ‖d‖ ≤ ‖w‖ * (C * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = x * ‖a‖ ^ 2 := by rw [hx]; ring
    have h2 : x * ‖a‖ ^ 2 ≤ x * (2 * e) := mul_le_mul_of_nonneg_left hae2 hx0
    have h3 := (abs_le.1 (h1.trans h2)).1
    have h4 : 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = 4 * e := by rw [he]; ring
    have h5 : 0 ≤ x * e := mul_nonneg hx0 he0
    nlinarith
  · have hbes := bessel2 w a Ra hRo hR
    set p := ⟪w, a⟫ with hp
    set q := ⟪w, Ra⟫ with hq
    set s := ⟪w, η⟫ with hs
    set m := ‖w‖ * ‖a‖ with hm
    have hm0 : 0 ≤ m := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hwb : ⟪w, b⟫ = q + s := by rw [hb, inner_add_right]
    have hq1 : |q| ≤ m := by
      have := abs_real_inner_le_norm w Ra
      rwa [hR] at this
    have hs1 : |s| ≤ x * m := by
      refine (abs_real_inner_le_norm w η).trans ?_
      calc ‖w‖ * ‖η‖ ≤ ‖w‖ * (C * ‖w‖ * ‖a‖) := mul_le_mul_of_nonneg_left hη (norm_nonneg _)
        _ = x * m := by rw [hx, hm]; ring
    have h1 : p ^ 2 + (q + s) ^ 2 ≤ m ^ 2 * (1 + 3 * x) := by
      have h2 : q * s ≤ m * (x * m) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hq1 hs1 (abs_nonneg _) hm0
      have h3 : s ^ 2 ≤ (x * m) ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
      have h4 : p ^ 2 + q ^ 2 ≤ m ^ 2 := by rw [hm, mul_pow]; exact hbes
      have h5 : x ^ 2 * m ^ 2 ≤ x * m ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg m)
        rw [pow_two]
        calc x * x ≤ x * 1 := mul_le_mul_of_nonneg_left (by linarith) hx0
          _ = x := mul_one x
      have h6 : (q + s) ^ 2 = q ^ 2 + 2 * (q * s) + s ^ 2 := by ring
      have h7 : m ^ 2 * (1 + 3 * x) = m ^ 2 + 3 * (x * m ^ 2) := by ring
      have h8 : m * (x * m) = x * m ^ 2 := by ring
      have h9 : (x * m) ^ 2 = x ^ 2 * m ^ 2 := by ring
      have h10 : 0 ≤ x * m ^ 2 := mul_nonneg hx0 (sq_nonneg m)
      rw [h6, h7]
      rw [h8] at h2
      rw [h9] at h3
      linarith only [h2, h3, h4, h5, h10]
    have h6 : m ^ 2 * (1 + 3 * x) ≤ ‖w‖ ^ 2 * ((1 + 2 * x) * e) * (1 + 3 * x) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [hm, mul_pow]
      exact mul_le_mul_of_nonneg_left hae (sq_nonneg _)
    have h7 : ‖w‖ ^ 2 * ((1 + 2 * x) * e) * (1 + 3 * x) ≤ ‖w‖ ^ 2 * (1 + 8 * x) * e := by
      have h8' : (1 + 2 * x) * (1 + 3 * x) ≤ 1 + 8 * x := by
        nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
      have := mul_le_mul_of_nonneg_left h8' (mul_nonneg (sq_nonneg ‖w‖) he0)
      calc ‖w‖ ^ 2 * ((1 + 2 * x) * e) * (1 + 3 * x)
          = ‖w‖ ^ 2 * e * ((1 + 2 * x) * (1 + 3 * x)) := by ring
        _ ≤ ‖w‖ ^ 2 * e * (1 + 8 * x) := this
        _ = ‖w‖ ^ 2 * (1 + 8 * x) * e := by ring
    have h9 := h1.trans (h6.trans h7)
    have h10 : (2 * p) ^ 2 + (2 * (q + s)) ^ 2 = 4 * (p ^ 2 + (q + s) ^ 2) := by ring
    have h11 : 4 * ‖w‖ ^ 2 * (1 + 8 * x) * e = 4 * (‖w‖ ^ 2 * (1 + 8 * x) * e) := by ring
    rw [hwb, h10, h11]
    exact mul_le_mul_of_nonneg_left h9 (by norm_num)

end Algebra

section Double

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Dbl (F : Type) [NormedAddCommGroup F] := PiLp 2 (fun _ : Fin 2 => F)

/-- `v ↦ (L v, L (J₀ v))`: coordinates in which `J₀` is an isometry. -/
def lam (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) : E →L[ℝ] Dbl F :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => F)).symm :
      (Fin 2 → F) →L[ℝ] Dbl F).comp (ContinuousLinearMap.pi ![L, L.comp J₀])

theorem lam_zero (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) (v : E) : lam L J₀ v 0 = L v := rfl

theorem lam_one (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) (v : E) : lam L J₀ v 1 = L (J₀ v) := rfl

def rot (x : Dbl F) : Dbl F := (WithLp.equiv 2 (Fin 2 → F)).symm ![x 1, -x 0]

theorem rot_zero (x : Dbl F) : rot x 0 = x 1 := rfl

theorem rot_one (x : Dbl F) : rot x 1 = -x 0 := rfl

theorem dbl_norm_sq (x : Dbl F) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem norm_rot (x : Dbl F) : ‖rot x‖ = ‖x‖ := by
  have h : ‖rot x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [dbl_norm_sq, dbl_norm_sq, rot_zero, rot_one, norm_neg, add_comm]
  have h' := (sq_eq_sq_iff_abs_eq_abs _ _).1 h
  rwa [abs_norm, abs_norm] at h'

theorem inner_rot (x : Dbl F) : ⟪x, rot x⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, rot_zero, rot_one, inner_neg_right,
    real_inner_comm (x 0), add_neg_cancel]

theorem lam_rot (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) (v : E) (h : J₀ (J₀ v) = -v) :
    lam L J₀ (J₀ v) = rot (lam L J₀ v) := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · rfl
  · show L (J₀ (J₀ v)) = -(L v)
    rw [h, map_neg]

theorem le_lam (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) (CI : ℝ) (hCI0 : 0 ≤ CI)
    (hCI : ∀ v, ‖v‖ ≤ CI * ‖L v‖) (v : E) : ‖v‖ ≤ CI * ‖lam L J₀ v‖ := by
  refine (hCI v).trans (mul_le_mul_of_nonneg_left ?_ hCI0)
  have h : ‖L v‖ ^ 2 ≤ ‖lam L J₀ v‖ ^ 2 := by
    rw [dbl_norm_sq, lam_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

theorem lam_le (L : E →L[ℝ] F) (J₀ : E →L[ℝ] E) (N : ℝ) (hN : ‖J₀‖ ≤ N) (v : E) :
    ‖lam L J₀ v‖ ≤ ‖L‖ * (1 + N) * ‖v‖ := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have h1 : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  have h2 : ‖L (J₀ v)‖ ≤ ‖L‖ * (N * ‖v‖) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((J₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))) (norm_nonneg _))
  have h3 : ‖lam L J₀ v‖ ^ 2 ≤ (‖L‖ * (1 + N) * ‖v‖) ^ 2 := by
    rw [dbl_norm_sq, lam_zero, lam_one]
    have a1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have a2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have a3 : 0 ≤ (‖L‖ * ‖v‖) ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
    nlinarith
  have h4 : 0 ≤ ‖L‖ * (1 + N) * ‖v‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (by linarith)) (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero h4 h3

theorem second_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℂ → G) (w u v : ℂ)
    (h : DifferentiableAt ℝ (fderiv ℝ g) w) :
    fderiv ℝ (fun x => fderiv ℝ g x v) w u = fderiv ℝ (fderiv ℝ g) w u v := by
  rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v w)).fderiv]
  simp

set_option maxHeartbeats 1000000 in
/-- The two differential inequalities for `‖lam (U - v₀)‖²` along a holomorphic map. -/
theorem chart_ineq (J : E → E →L[ℝ] E) (T : Set E) (hT : IsOpen T) (hJ : ContDiffOn ℝ ∞ J T)
    (hJ2 : ∀ y ∈ T, ∀ v, J y (J y v) = -v) (K : Set E) (hKc : Convex ℝ K) (hKT : K ⊆ T)
    (N M : ℝ) (hN : ∀ y ∈ K, ‖J y‖ ≤ N) (hM : ∀ y ∈ K, ‖fderiv ℝ J y‖ ≤ M)
    (L : E →L[ℝ] F) (CI : ℝ) (hCI0 : 0 ≤ CI) (hCI : ∀ v, ‖v‖ ≤ CI * ‖L v‖)
    (v₀ : E) (hv₀ : v₀ ∈ K) (U : ℂ → E) (O : Set ℂ) (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O)
    (hUK : ∀ w ∈ O, U w ∈ K)
    (hhol : ∀ w ∈ O, fderiv ℝ U w Complex.I = J (U w) (fderiv ℝ U w 1))
    (C : ℝ) (hC : ‖L‖ * (1 + N) * M * CI ^ 2 * (2 * N + 1) ≤ C) (w : ℂ) (hw : w ∈ O)
    (W : ℂ → Dbl F) (hW : W = fun x => lam L (J v₀) (U x - v₀))
    (hsmall : C * ‖W w‖ ≤ 1 / 2) :
    (4 - 8 * C * ‖W w‖) * ((‖fderiv ℝ W w 1‖ ^ 2 + ‖fderiv ℝ W w Complex.I‖ ^ 2) / 2) ≤
        lap (fun x => ‖W x‖ ^ 2) w ∧
      (fderiv ℝ (fun x => ‖W x‖ ^ 2) w 1) ^ 2 +
          (fderiv ℝ (fun x => ‖W x‖ ^ 2) w Complex.I) ^ 2 ≤
        4 * ‖W w‖ ^ 2 * (1 + 8 * C * ‖W w‖) *
          ((‖fderiv ℝ W w 1‖ ^ 2 + ‖fderiv ℝ W w Complex.I‖ ^ 2) / 2) := by
  have hN0 : 0 ≤ N := (ContinuousLinearMap.opNorm_nonneg _).trans (hN v₀ hv₀)
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans (hM v₀ hv₀)
  set Λ := lam L (J v₀) with hΛ
  set CL := ‖L‖ * (1 + N) with hCL
  have hCL0 : 0 ≤ CL := mul_nonneg (norm_nonneg _) (by linarith)
  have hC0 : 0 ≤ C :=
    le_trans (mul_nonneg (mul_nonneg (mul_nonneg hCL0 hM0) (sq_nonneg _)) (by linarith)) hC
  -- derivatives of `U`
  have hUat : ∀ x ∈ O, ContDiffAt ℝ ∞ U x := fun x hx => hU.contDiffAt (hO.mem_nhds hx)
  have hUd : ∀ x ∈ O, HasFDerivAt U (fderiv ℝ U x) x := fun x hx =>
    ((hUat x hx).differentiableAt (by simp)).hasFDerivAt
  have hUd1 : ContDiffOn ℝ ∞ (fderiv ℝ U) O := hU.fderiv_of_isOpen hO (by simp)
  have hUd2 : DifferentiableAt ℝ (fderiv ℝ U) w :=
    (hUd1.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ U) w with hD2
  have hsym : D2 1 Complex.I = D2 Complex.I 1 :=
    second_derivative_symmetric_of_eventually (f := U) (f' := fderiv ℝ U)
      (Filter.eventually_of_mem (hO.mem_nhds hw) hUd) hUd2.hasFDerivAt 1 Complex.I
  have hPd : ∀ v : ℂ, HasFDerivAt (fun x => fderiv ℝ U x v) (D2.flip v) w := by
    intro v
    have h := hUd2.hasFDerivAt.clm_apply (hasFDerivAt_const v w)
    simpa using h
  have hUwT : U w ∈ T := hKT (hUK w hw)
  have hJd : HasFDerivAt J (fderiv ℝ J (U w)) (U w) :=
    ((hJ.contDiffAt (hT.mem_nhds hUwT)).differentiableAt (by simp)).hasFDerivAt
  have hA := hJd.comp w (hUd w hw)
  set P := fderiv ℝ U w 1 with hP
  set Q := fderiv ℝ U w Complex.I with hQ
  have hQP : Q = J (U w) P := hhol w hw
  have eQ : ∀ u : ℂ, D2 u Complex.I = J (U w) (D2 u 1) + fderiv ℝ J (U w) (fderiv ℝ U w u) P := by
    intro u
    have hev : (fun x => fderiv ℝ U x Complex.I) =ᶠ[𝓝 w]
        fun x => (J ∘ U) x (fderiv ℝ U x 1) := by
      filter_upwards [hO.mem_nhds hw] with x hx
      exact hhol x hx
    have h := ((hPd Complex.I).congr_of_eventuallyEq hev.symm).unique (hA.clm_apply (hPd 1))
    have h' := DFunLike.congr_fun h u
    simpa using h'
  have eP : ∀ u : ℂ, D2 u 1 =
      -(J (U w) (D2 u Complex.I) + fderiv ℝ J (U w) (fderiv ℝ U w u) Q) := by
    intro u
    have hev : (fun x => fderiv ℝ U x 1) =ᶠ[𝓝 w]
        fun x => -((J ∘ U) x (fderiv ℝ U x Complex.I)) := by
      filter_upwards [hO.mem_nhds hw] with x hx
      rw [Function.comp_apply, hhol x hx, hJ2 _ (hKT (hUK x hx)), neg_neg]
    have h := ((hPd 1).congr_of_eventuallyEq hev.symm).unique
      (hA.clm_apply (hPd Complex.I)).neg
    have h' := DFunLike.congr_fun h u
    simpa using h'
  have hΔ : D2 1 1 + D2 Complex.I Complex.I =
      fderiv ℝ J (U w) Q P - fderiv ℝ J (U w) P Q := by
    rw [eP 1, eQ Complex.I, hsym, ← hP, ← hQ]
    abel
  -- derivatives of `W`
  have hWd : ∀ x ∈ O, HasFDerivAt W (Λ.comp (fderiv ℝ U x)) x := by
    intro x hx
    rw [hW]
    exact Λ.hasFDerivAt.comp x ((hUd x hx).sub_const v₀)
  have hWv : ∀ v : ℂ, fderiv ℝ W w v = Λ (fderiv ℝ U w v) := by
    intro v
    rw [(hWd w hw).fderiv]
    rfl
  have hWdv : ∀ v : ℂ, HasFDerivAt (fun x => Λ (fderiv ℝ U x v)) (Λ.comp (D2.flip v)) w :=
    fun v => Λ.hasFDerivAt.comp w (hPd v)
  -- derivatives of `‖W‖²`
  have hWs : ContDiffOn ℝ ∞ W O := by
    rw [hW]
    exact Λ.contDiff.comp_contDiffOn (hU.sub contDiffOn_const)
  have hF : ContDiffOn ℝ ∞ (fun x => ‖W x‖ ^ 2) O := hWs.norm_sq ℝ
  have hFd1 : ∀ x ∈ O, ∀ v : ℂ,
      fderiv ℝ (fun x => ‖W x‖ ^ 2) x v = 2 * ⟪W x, Λ (fderiv ℝ U x v)⟫ := by
    intro x hx v
    rw [((hWd x hx).norm_sq).fderiv]
    simp [innerSL_apply]
    ring
  have hFdd : DifferentiableAt ℝ (fderiv ℝ (fun x => ‖W x‖ ^ 2)) w :=
    ((hF.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hw)).differentiableAt
      (by simp)
  have hF2 : ∀ v : ℂ, fderiv ℝ (fderiv ℝ (fun x => ‖W x‖ ^ 2)) w v v =
      2 * (‖Λ (fderiv ℝ U w v)‖ ^ 2 + ⟪W w, Λ (D2 v v)⟫) := by
    intro v
    rw [← second_apply _ w v v hFdd]
    have hev : (fun x => fderiv ℝ (fun x => ‖W x‖ ^ 2) x v) =ᶠ[𝓝 w]
        fun x => 2 * ⟪W x, Λ (fderiv ℝ U x v)⟫ := by
      filter_upwards [hO.mem_nhds hw] with x hx
      exact hFd1 x hx v
    rw [hev.fderiv_eq]
    have h := (((hWd w hw).inner ℝ (hWdv v)).const_mul (2 : ℝ))
    rw [h.fderiv]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply, real_inner_self_eq_norm_sq]
    ring
  have hlap : lap (fun x => ‖W x‖ ^ 2) w =
      2 * (‖Λ P‖ ^ 2 + ‖Λ Q‖ ^ 2) + 2 * ⟪W w, Λ (D2 1 1 + D2 Complex.I Complex.I)⟫ := by
    unfold lap
    rw [hF2 1, hF2 Complex.I, ← hP, ← hQ, map_add, inner_add_right]
    ring
  -- estimates
  have hPQ : ‖Q‖ ≤ N * ‖P‖ := by
    rw [hQP]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hN _ (hUK w hw)) (norm_nonneg _))
  have hPΛ : ‖P‖ ≤ CI * ‖Λ P‖ := le_lam L _ CI hCI0 hCI P
  have hΛle : ∀ v, ‖Λ v‖ ≤ CL * ‖v‖ := fun v => lam_le L _ N (hN v₀ hv₀) v
  have hCC : CL * M * CI ^ 2 * (2 * N + 1) ≤ C := hC
  have hDJ : ∀ a b : E, ‖fderiv ℝ J (U w) a b‖ ≤ M * ‖a‖ * ‖b‖ := by
    intro a b
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (hUK w hw)) (norm_nonneg _))
  have hd : ‖Λ (D2 1 1 + D2 Complex.I Complex.I)‖ ≤ C * ‖Λ P‖ ^ 2 := by
    have h1 : ‖D2 1 1 + D2 Complex.I Complex.I‖ ≤ 2 * M * N * ‖P‖ ^ 2 := by
      rw [hΔ]
      refine (norm_sub_le _ _).trans ?_
      have a1 := hDJ Q P
      have a2 := hDJ P Q
      have a3 : M * ‖P‖ * ‖Q‖ ≤ M * ‖P‖ * (N * ‖P‖) :=
        mul_le_mul_of_nonneg_left hPQ (mul_nonneg hM0 (norm_nonneg _))
      calc ‖fderiv ℝ J (U w) Q P‖ + ‖fderiv ℝ J (U w) P Q‖
          ≤ M * ‖Q‖ * ‖P‖ + M * ‖P‖ * ‖Q‖ := add_le_add a1 a2
        _ = M * ‖P‖ * ‖Q‖ + M * ‖P‖ * ‖Q‖ := by ring
        _ ≤ M * ‖P‖ * (N * ‖P‖) + M * ‖P‖ * (N * ‖P‖) := add_le_add a3 a3
        _ = 2 * M * N * ‖P‖ ^ 2 := by ring
    have h2 : ‖P‖ ^ 2 ≤ CI ^ 2 * ‖Λ P‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hPΛ 2
    have h3 : ‖Λ (D2 1 1 + D2 Complex.I Complex.I)‖ ≤ CL * (2 * M * N * (CI ^ 2 * ‖Λ P‖ ^ 2)) :=
      (hΛle _).trans (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg zero_le_two hM0) hN0)))
        hCL0)
    refine h3.trans ?_
    have h4 : 0 ≤ CL * M * CI ^ 2 * ‖Λ P‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL0 hM0) (sq_nonneg _)) (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right hCC (sq_nonneg ‖Λ P‖)
    calc CL * (2 * M * N * (CI ^ 2 * ‖Λ P‖ ^ 2))
        = CL * M * CI ^ 2 * ‖Λ P‖ ^ 2 * (2 * N) := by ring
      _ ≤ CL * M * CI ^ 2 * ‖Λ P‖ ^ 2 * (2 * N + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h4
      _ = CL * M * CI ^ 2 * (2 * N + 1) * ‖Λ P‖ ^ 2 := by ring
      _ ≤ C * ‖Λ P‖ ^ 2 := h5
  set η := Λ ((J (U w) - J v₀) P) with hηdef
  have hWw : W w = Λ (U w - v₀) := by rw [hW]
  have hη : ‖η‖ ≤ C * ‖W w‖ * ‖Λ P‖ := by
    have h1 : ‖J (U w) - J v₀‖ ≤ M * ‖U w - v₀‖ :=
      hKc.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => (hJ.contDiffAt (hT.mem_nhds (hKT hy))).differentiableAt (by simp))
        hM hv₀ (hUK w hw)
    have h2 : ‖U w - v₀‖ ≤ CI * ‖W w‖ := by
      rw [hWw]
      exact le_lam L _ CI hCI0 hCI _
    have h3 : ‖(J (U w) - J v₀) P‖ ≤ M * (CI * ‖W w‖) * (CI * ‖Λ P‖) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) hPΛ (norm_nonneg _)
        (mul_nonneg hM0 (mul_nonneg hCI0 (norm_nonneg _)))
    have h4 : ‖η‖ ≤ CL * (M * (CI * ‖W w‖) * (CI * ‖Λ P‖)) :=
      (hΛle _).trans (mul_le_mul_of_nonneg_left h3 hCL0)
    refine h4.trans ?_
    have h5 : CL * M * CI ^ 2 ≤ C := by
      have h6 : 0 ≤ CL * M * CI ^ 2 := mul_nonneg (mul_nonneg hCL0 hM0) (sq_nonneg _)
      refine le_trans ?_ hCC
      exact le_mul_of_one_le_right h6 (by linarith only [hN0])
    have h7 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (norm_nonneg (W w)) (norm_nonneg (Λ P)))
    calc CL * (M * (CI * ‖W w‖) * (CI * ‖Λ P‖))
        = CL * M * CI ^ 2 * (‖W w‖ * ‖Λ P‖) := by ring
      _ ≤ C * (‖W w‖ * ‖Λ P‖) := h7
      _ = C * ‖W w‖ * ‖Λ P‖ := by ring
  have hb : Λ Q = rot (Λ P) + η := by
    have h1 : Q = J v₀ P + (J (U w) - J v₀) P := by
      rw [hQP, ContinuousLinearMap.sub_apply]
      abel
    rw [h1, map_add, hΛ, lam_rot L (J v₀) P (hJ2 _ (hKT hv₀) P)]
  have key := pointwise (W w) (Λ P) (Λ Q) (Λ (D2 1 1 + D2 Complex.I Complex.I)) η (rot (Λ P))
    C hC0 (norm_rot _) (inner_rot _) hb hη hd hsmall
  rw [hWv 1, hWv Complex.I, ← hP, ← hQ, hlap, hFd1 w hw 1, hFd1 w hw Complex.I, ← hP, ← hQ]
  exact key

end Double

end ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Local
