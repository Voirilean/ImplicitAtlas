import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Gauss

/-!
# Heat kernels form an approximate identity

Folland, *Real Analysis*, Theorem 8.15 (b), for the Gaussian kernels `gaussK t`: if `f` is
integrable and continuous at `x`, then `(f * gaussK t) x` tends to `f x` as `t` decreases to `0`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real

/-- The heat kernel is bounded by its value at the origin. -/
lemma gaussK_le_top (t : ℝ) (ht : 0 < t) (y : ℝ) : gaussK t y ≤ (Real.sqrt (4 * π * t))⁻¹ := by
  unfold gaussK
  have h : Real.exp (-(y ^ 2 / (4 * t))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ y ^ 2 / (4 * t) := by positivity
    linarith
  exact mul_le_of_le_one_right (by positivity) h

/-- Away from the origin the heat kernel is bounded by its value at distance `η`. -/
lemma gaussK_le_far (t : ℝ) (ht : 0 < t) {η y : ℝ} (hη : 0 < η) (hy : η ≤ |y|) :
    gaussK t y ≤ (Real.sqrt (4 * π * t))⁻¹ * Real.exp (-(η ^ 2 / (4 * t))) := by
  unfold gaussK
  have h2 : η ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ hη.le hy 2
  have h : Real.exp (-(y ^ 2 / (4 * t))) ≤ Real.exp (-(η ^ 2 / (4 * t))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_right h2 (by positivity)
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The tail of the heat kernel is dominated by the kernel at doubled time. -/
lemma gaussK_le_double (t : ℝ) (ht : 0 < t) {η y : ℝ} (hη : 0 < η) (hy : η ≤ |y|) :
    gaussK t y ≤ (Real.sqrt 2 * Real.exp (-(η ^ 2 / (8 * t)))) * gaussK (2 * t) y := by
  unfold gaussK
  have h2 : η ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ hη.le hy 2
  have hs : Real.sqrt (4 * π * (2 * t)) = Real.sqrt 2 * Real.sqrt (4 * π * t) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpos : 0 < Real.sqrt (4 * π * t) := Real.sqrt_pos.2 (by positivity)
  have hrw : (Real.sqrt 2 * Real.exp (-(η ^ 2 / (8 * t)))) *
        ((Real.sqrt (4 * π * (2 * t)))⁻¹ * Real.exp (-(y ^ 2 / (4 * (2 * t))))) =
      (Real.sqrt (4 * π * t))⁻¹ *
        (Real.exp (-(η ^ 2 / (8 * t))) * Real.exp (-(y ^ 2 / (8 * t)))) := by
    rw [hs, show (4 : ℝ) * (2 * t) = 8 * t by ring]
    field_simp
    ring
  rw [hrw, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h3 : η ^ 2 / (8 * t) ≤ y ^ 2 / (8 * t) := div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : y ^ 2 / (4 * t) = y ^ 2 / (8 * t) + y ^ 2 / (8 * t) := by
    field_simp
    ring
  linarith

/-- `exp (-u) ≤ u⁻¹` for positive `u`. -/
lemma exp_neg_le_inv_of_pos {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ u⁻¹ := by
  rw [Real.exp_neg]
  apply inv_anti₀ hu
  linarith [Real.add_one_le_exp u]

/-- Folland 8.15 (b): the heat kernels form an approximate identity at every continuity point
of an integrable function. -/
theorem gaussK_approx_identity {f : ℝ → ℂ} (hf : Integrable f volume) {x : ℝ}
    (hx : ContinuousAt f x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
      ‖conv1D f (fun y => (gaussK t y : ℂ)) x - f x‖ < ε := by
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  set N : ℝ := ∫ y, ‖f y‖ ∂volume with hN
  have hN0 : 0 ≤ N := integral_nonneg fun y => norm_nonneg _
  set C : ℝ := 4 / (Real.sqrt (4 * π) * η ^ 2) * N + ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) + 1
    with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min 1 ((ε / (4 * C)) ^ 2), lt_min one_pos (by positivity), fun t ht => ?_⟩
  obtain ⟨ht0, htδ⟩ := ht
  have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : t < (ε / (4 * C)) ^ 2 := lt_of_lt_of_le htδ (min_le_right _ _)
  have h2t : 0 < 2 * t := by positivity
  set M : ℝ := (Real.sqrt (4 * π * t))⁻¹ * Real.exp (-(η ^ 2 / (4 * t))) with hM
  set T : ℝ := Real.sqrt 2 * Real.exp (-(η ^ 2 / (8 * t))) with hT
  have hM0 : 0 ≤ M := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hfs : Integrable (fun y => f (x - y)) volume := hf.comp_sub_left x
  have hGm : AEStronglyMeasurable (fun y => (gaussK t y : ℂ)) volume :=
    (integrable_gaussK t ht0).ofReal.aestronglyMeasurable
  have hGb : ∀ y, ‖(gaussK t y : ℂ)‖ ≤ (Real.sqrt (4 * π * t))⁻¹ := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (gaussK_nonneg t y)]
    exact gaussK_le_top t ht0 y
  have h1 : Integrable (fun y => f (x - y) * (gaussK t y : ℂ)) volume := by
    have h := hfs.bdd_mul hGm ⟨_, hGb⟩
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    exact mul_comm _ _
  have hGc : Integrable (fun y => (gaussK t y : ℂ)) volume := (integrable_gaussK t ht0).ofReal
  have h2 : Integrable (fun y => (gaussK t y : ℂ) * f x) volume := hGc.mul_const _
  have hmass : ∫ y, (gaussK t y : ℂ) * f x ∂volume = f x := by
    rw [integral_mul_right]
    have h : ∫ y, (gaussK t y : ℂ) ∂volume = ((∫ y, gaussK t y ∂volume : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrable_gaussK t ht0)
    rw [h, integral_gaussK t ht0, Complex.ofReal_one, one_mul]
  have hdiff : conv1D f (fun y => (gaussK t y : ℂ)) x - f x =
      ∫ y, (f (x - y) * (gaussK t y : ℂ) - (gaussK t y : ℂ) * f x) ∂volume := by
    rw [integral_sub h1 h2, hmass]
    rfl
  have i1 : Integrable (fun y => ε / 2 * gaussK t y) volume :=
    (integrable_gaussK t ht0).const_mul _
  have i2 : Integrable (fun y => M * ‖f (x - y)‖) volume := hfs.norm.const_mul _
  have i3 : Integrable (fun y => ‖f x‖ * T * gaussK (2 * t) y) volume :=
    (integrable_gaussK _ h2t).const_mul _
  have hpt : ∀ y, ‖f (x - y) * (gaussK t y : ℂ) - (gaussK t y : ℂ) * f x‖ ≤
      ε / 2 * gaussK t y + M * ‖f (x - y)‖ + ‖f x‖ * T * gaussK (2 * t) y := by
    intro y
    have hG : 0 ≤ gaussK t y := gaussK_nonneg t y
    have hG2 : 0 ≤ gaussK (2 * t) y := gaussK_nonneg _ y
    have e : f (x - y) * (gaussK t y : ℂ) - (gaussK t y : ℂ) * f x =
        (gaussK t y : ℂ) * (f (x - y) - f x) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG]
    have p2 : 0 ≤ M * ‖f (x - y)‖ := mul_nonneg hM0 (norm_nonneg _)
    have p3 : 0 ≤ ‖f x‖ * T * gaussK (2 * t) y :=
      mul_nonneg (mul_nonneg (norm_nonneg _) hT0) hG2
    by_cases hy : |y| < η
    · have hd : dist (x - y) x < η := by
        rw [Real.dist_eq]
        simpa [abs_neg] using hy
      have h := hcont hd
      rw [dist_eq_norm] at h
      have p1 : gaussK t y * ‖f (x - y) - f x‖ ≤ ε / 2 * gaussK t y := by
        rw [mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left h.le hG
      linarith
    · have hy' : η ≤ |y| := le_of_not_lt hy
      have p1 : 0 ≤ ε / 2 * gaussK t y := mul_nonneg (by positivity) hG
      have a : gaussK t y * ‖f (x - y)‖ ≤ M * ‖f (x - y)‖ :=
        mul_le_mul_of_nonneg_right (gaussK_le_far t ht0 hη hy') (norm_nonneg _)
      have b : gaussK t y * ‖f x‖ ≤ ‖f x‖ * T * gaussK (2 * t) y := by
        have hb := mul_le_mul_of_nonneg_right (gaussK_le_double t ht0 hη hy') (norm_nonneg (f x))
        calc gaussK t y * ‖f x‖ ≤ T * gaussK (2 * t) y * ‖f x‖ := hb
          _ = ‖f x‖ * T * gaussK (2 * t) y := by ring
      have c : gaussK t y * ‖f (x - y) - f x‖ ≤
          gaussK t y * ‖f (x - y)‖ + gaussK t y * ‖f x‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hG
      linarith
  have hshift : ∫ y, ‖f (x - y)‖ ∂volume = N :=
    integral_sub_left_eq_self (fun y => ‖f y‖) volume x
  have hbound : ‖conv1D f (fun y => (gaussK t y : ℂ)) x - f x‖ ≤ ε / 2 + M * N + ‖f x‖ * T := by
    rw [hdiff]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have i12 : Integrable (fun y => ε / 2 * gaussK t y + M * ‖f (x - y)‖) volume := i1.add i2
    have i123 : Integrable
        (fun y => ε / 2 * gaussK t y + M * ‖f (x - y)‖ + ‖f x‖ * T * gaussK (2 * t) y) volume :=
      i12.add i3
    refine le_trans (integral_mono (h1.sub h2).norm i123 hpt) (le_of_eq ?_)
    rw [integral_add i12 i3, integral_add i1 i2, integral_mul_left, integral_mul_left,
      integral_mul_left, integral_gaussK t ht0, integral_gaussK _ h2t, hshift, mul_one, mul_one]
  have hsq : Real.sqrt t < ε / (4 * C) := by
    have h := Real.sqrt_lt_sqrt ht0.le ht2
    rwa [Real.sqrt_sq (by positivity)] at h
  have hts : t ≤ Real.sqrt t := by
    have h := Real.sqrt_le_sqrt (show t ^ 2 ≤ t by nlinarith)
    rwa [Real.sqrt_sq ht0.le] at h
  have hMb : M ≤ 4 / (Real.sqrt (4 * π) * η ^ 2) * Real.sqrt t := by
    have hu : 0 < η ^ 2 / (4 * t) := by positivity
    have he := exp_neg_le_inv_of_pos hu
    have hs : Real.sqrt (4 * π * t) = Real.sqrt (4 * π) * Real.sqrt t :=
      Real.sqrt_mul (by positivity) t
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hsp : 0 < Real.sqrt (4 * π) := Real.sqrt_pos.2 (by positivity)
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    calc M ≤ (Real.sqrt (4 * π * t))⁻¹ * (η ^ 2 / (4 * t))⁻¹ :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = 4 / (Real.sqrt (4 * π) * η ^ 2) * Real.sqrt t := by
        have key : ∀ a s : ℝ, a ≠ 0 → s ≠ 0 →
            (a * s)⁻¹ * (η ^ 2 / (4 * (s * s)))⁻¹ = 4 / (a * η ^ 2) * s := by
          intro a s ha hs'
          have hη' : η ≠ 0 := hη.ne'
          field_simp
          ring
        have h := key _ _ hsp.ne' hst.ne'
        rwa [hsq2, ← hs] at h
  have hTb : T ≤ Real.sqrt 2 * (8 / η ^ 2) * t := by
    have hu : 0 < η ^ 2 / (8 * t) := by positivity
    have he := exp_neg_le_inv_of_pos hu
    have e : (η ^ 2 / (8 * t))⁻¹ = 8 / η ^ 2 * t := by
      rw [inv_div]
      ring
    rw [e] at he
    rw [hT, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2)
  have hfinal : M * N + ‖f x‖ * T ≤ C * Real.sqrt t := by
    have a : M * N ≤ 4 / (Real.sqrt (4 * π) * η ^ 2) * N * Real.sqrt t := by
      calc M * N ≤ (4 / (Real.sqrt (4 * π) * η ^ 2) * Real.sqrt t) * N :=
            mul_le_mul_of_nonneg_right hMb hN0
        _ = 4 / (Real.sqrt (4 * π) * η ^ 2) * N * Real.sqrt t := by ring
    have b : ‖f x‖ * T ≤ ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t := by
      have h1 : T ≤ Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t :=
        le_trans hTb (mul_le_mul_of_nonneg_left hts (by positivity))
      calc ‖f x‖ * T ≤ ‖f x‖ * (Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t := by ring
    have c : C * Real.sqrt t = 4 / (Real.sqrt (4 * π) * η ^ 2) * N * Real.sqrt t +
        ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t + Real.sqrt t := by
      rw [hC]
      ring
    calc M * N + ‖f x‖ * T
        ≤ 4 / (Real.sqrt (4 * π) * η ^ 2) * N * Real.sqrt t +
          ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t := add_le_add a b
      _ ≤ 4 / (Real.sqrt (4 * π) * η ^ 2) * N * Real.sqrt t +
          ‖f x‖ * Real.sqrt 2 * (8 / η ^ 2) * Real.sqrt t + Real.sqrt t :=
        le_add_of_nonneg_right (Real.sqrt_nonneg t)
      _ = C * Real.sqrt t := c.symm
  have hlast : C * Real.sqrt t < ε / 2 := by
    have h := mul_lt_mul_of_pos_left hsq hC0
    have e : C * (ε / (4 * C)) = ε / 4 := by
      field_simp
      ring
    rw [e] at h
    exact lt_of_lt_of_le h (by linarith)
  calc ‖conv1D f (fun y => (gaussK t y : ℂ)) x - f x‖
      ≤ ε / 2 + M * N + ‖f x‖ * T := hbound
    _ = ε / 2 + (M * N + ‖f x‖ * T) := by ring
    _ ≤ ε / 2 + C * Real.sqrt t := add_le_add le_rfl hfinal
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt le_rfl hlast
    _ = ε := by ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
