import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.BeurlingLp
import Mathlib.Analysis.Fourier.Inversion

/-!
Auxiliary 1D and 2D Fourier transform lemmas for compactly supported smooth functions
on `ℝ²`, used in the `L^p` Calderón-Zygmund estimate for `∂̄`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real FourierTransform

/-- First partial derivative `∂₁ u`. -/
def d1C (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := deriv (fun s : ℝ => u (s, x.2)) x.1

/-- Second partial derivative `∂₂ u`. -/
def d2C (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := deriv (fun t : ℝ => u (x.1, t)) x.2

/-- Cauchy-Riemann operator `2 ∂̄ u = ∂₁ u + i ∂₂ u`. -/
def dbarC (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := d1C u x + Complex.I * d2C u x

/-- Holomorphic derivative `2 ∂ u = ∂₁ u - i ∂₂ u`. -/
def dholC (u : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ := d1C u x - Complex.I * d2C u x

/-- 2D Fourier transform `ξ ↦ ∫ x, exp(-2π i (x₁ ξ₁ + x₂ ξ₂)) f(x) dx`. -/
def fourier2 (f : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) : ℂ :=
  ∫ x : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * f x

lemma norm_exp_neg_two_pi_I (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (-2 * Real.pi * Complex.I * (r : ℂ)) = ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- 1D Fourier integration by parts for compactly supported `C¹` functions. -/
lemma integral_exp_mul_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (ξ : ℝ) :
    ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ : ℝ) : ℂ)) * deriv g t =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ : ℝ) : ℂ)) * g t := by
  let E : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ : ℝ) : ℂ))
  have hE_diff : ∀ t, HasDerivAt E ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * E t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ))
        ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul _
    have h2 : (fun s : ℝ => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ)) =
        fun s : ℝ => -2 * Real.pi * Complex.I * ((s * ξ : ℝ) : ℂ) := by ext s; push_cast; ring
    rw [h2, mul_one] at h1; simpa only [E, mul_comm] using h1.cexp
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hint1 : Integrable (fun t => E t * g t) volume :=
    (hE_cont.mul hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun t => E t * deriv g t) volume :=
    (hE_cont.mul (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hsupp.deriv.mul_left
  have hEq : (fun t => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * E t * g t + E t * deriv g t) =
      fun t => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (E t * g t) + E t * deriv g t := by ext t; ring
  have hprod_int : Integrable (fun t => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * E t * g t + E t * deriv g t) volume := by
    rw [hEq]; exact (hint1.const_mul _).add hint2
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hlim_top : Tendsto (fun t => E t * g t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R + 1, fun t ht => by
      have hg0 : g t = 0 := image_eq_zero_of_nmem_tsupport fun hmem => by
        have := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
        linarith [le_abs_self t]
      simp [hg0]⟩)
  have hlim_bot : Tendsto (fun t => E t * g t) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-(R + 1), fun t ht => by
      have hg0 : g t = 0 := image_eq_zero_of_nmem_tsupport fun hmem => by
        have := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
        linarith [neg_le_abs t]
      simp [hg0]⟩)
  have hzero : ∫ t : ℝ, ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * E t * g t + E t * deriv g t) = 0 := by
    simpa only [sub_self] using
      integral_of_hasDerivAt_of_tendsto (fun t => (hE_diff t).mul (hg.differentiable le_rfl t).hasDerivAt)
        hprod_int hlim_bot hlim_top
  rw [hEq, integral_add (hint1.const_mul _) hint2, integral_mul_left] at hzero
  linear_combination hzero

lemma fourierIntegral_eq_exp (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ : ℝ) : ℂ)) * f t := by
  rw [Real.fourierIntegral_eq']; congr 1; ext t; congr 1
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

lemma fourierIntegralInv_eq_exp (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) * f ξ := by
  rw [Real.fourierIntegralInv_eq']; congr 1; ext ξ; congr 1
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

lemma contDiff_d1C {n : ℕ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (d1C u) := by
  have heq : d1C u = fun x => fderiv ℝ u x (1, 0) := by
    ext x
    exact ((hu.differentiable (by norm_cast; omega) x).hasFDerivAt.comp_hasDerivAt x.1
      ((hasDerivAt_id x.1).prod (hasDerivAt_const x.1 x.2))).deriv
  rw [heq]; exact (hu.fderiv_right (by norm_cast)).clm_apply contDiff_const

lemma contDiff_d2C {n : ℕ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (d2C u) := by
  have heq : d2C u = fun x => fderiv ℝ u x (0, 1) := by
    ext x
    exact ((hu.differentiable (by norm_cast; omega) x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prod (hasDerivAt_id x.2))).deriv
  rw [heq]; exact (hu.fderiv_right (by norm_cast)).clm_apply contDiff_const

lemma hasCompactSupport_d1C {u : ℝ × ℝ → ℂ} (hsupp : HasCompactSupport u) : HasCompactSupport (d1C u) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
  by_contra hnot
  have h0 : (fun s => u (s, x.2)) =ᶠ[𝓝 x.1] fun _ => 0 := by
    filter_upwards [((isClosed_tsupport u).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
      with s hs; exact image_eq_zero_of_nmem_tsupport hs
  exact hx (by unfold d1C; rw [h0.deriv_eq, deriv_const])

lemma hasCompactSupport_d2C {u : ℝ × ℝ → ℂ} (hsupp : HasCompactSupport u) : HasCompactSupport (d2C u) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
  by_contra hnot
  have h0 : (fun t => u (x.1, t)) =ᶠ[𝓝 x.2] fun _ => 0 := by
    filter_upwards [((isClosed_tsupport u).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
      with t ht; exact image_eq_zero_of_nmem_tsupport ht
  exact hx (by unfold d2C; rw [h0.deriv_eq, deriv_const])

lemma integrable_exp_mul_2d {f : ℝ × ℝ → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) (ξ : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * f x) volume :=
  ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))))).mul hfc).integrable_of_hasCompactSupport
    hfs.mul_left

lemma fourier2_d1C {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (ξ : ℝ × ℝ) :
    fourier2 (d1C u) ξ = (2 * Real.pi * Complex.I * (ξ.1 : ℂ)) * fourier2 u ξ := by
  unfold fourier2
  rw [Measure.volume_eq_prod,
      integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_exp_mul_2d (contDiff_d1C (n := 0) hu).continuous (hasCompactSupport_d1C hsupp) ξ),
      integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_exp_mul_2d hu.continuous hsupp ξ),
      ← integral_mul_left]
  congr 1; ext y
  have hstep : ∀ (f : ℝ × ℝ → ℂ) (s : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * ((s * ξ.1 + y * ξ.2 : ℝ) : ℂ)) * f (s, y) =
      Complex.exp (-2 * Real.pi * Complex.I * ((y * ξ.2 : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((s * ξ.1 : ℝ) : ℂ)) * f (s, y)) := fun f s => by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hstep, integral_mul_left]
  have hslice_cd : ContDiff ℝ 1 (fun s : ℝ => u (s, y)) := hu.comp (contDiff_id.prod contDiff_const)
  have hslice_supp : HasCompactSupport (fun s : ℝ => u (s, y)) :=
    HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
      fun s hs => ⟨(s, y), subset_tsupport u hs, rfl⟩
  rw [show (fun s => Complex.exp (-2 * Real.pi * Complex.I * ((s * ξ.1 : ℝ) : ℂ)) * d1C u (s, y)) =
      (fun s => Complex.exp (-2 * Real.pi * Complex.I * ((s * ξ.1 : ℝ) : ℂ)) * deriv (fun t => u (t, y)) s) from rfl,
      integral_exp_mul_deriv hslice_cd hslice_supp ξ.1]
  ring

lemma fourier2_d2C {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (ξ : ℝ × ℝ) :
    fourier2 (d2C u) ξ = (2 * Real.pi * Complex.I * (ξ.2 : ℂ)) * fourier2 u ξ := by
  unfold fourier2
  rw [Measure.volume_eq_prod,
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrable_exp_mul_2d (contDiff_d2C (n := 0) hu).continuous (hasCompactSupport_d2C hsupp) ξ),
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrable_exp_mul_2d hu.continuous hsupp ξ),
      ← integral_mul_left]
  congr 1; ext x
  have hstep : ∀ (f : ℝ × ℝ → ℂ) (t : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * ((x * ξ.1 + t * ξ.2 : ℝ) : ℂ)) * f (x, t) =
      Complex.exp (-2 * Real.pi * Complex.I * ((x * ξ.1 : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ.2 : ℝ) : ℂ)) * f (x, t)) := fun f t => by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hstep, integral_mul_left]
  have hslice_cd : ContDiff ℝ 1 (fun t : ℝ => u (x, t)) := hu.comp (contDiff_const.prod contDiff_id)
  have hslice_supp : HasCompactSupport (fun t : ℝ => u (x, t)) :=
    HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun t ht => ⟨(x, t), subset_tsupport u ht, rfl⟩
  rw [show (fun t => Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ.2 : ℝ) : ℂ)) * d2C u (x, t)) =
      (fun t => Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ.2 : ℝ) : ℂ)) * deriv (fun s => u (x, s)) t) from rfl,
      integral_exp_mul_deriv hslice_cd hslice_supp ξ.2]
  ring

lemma norm_fourier2_le (f : ℝ × ℝ → ℂ) (ξ : ℝ × ℝ) :
    ‖fourier2 f ξ‖ ≤ ∫ x : ℝ × ℝ, ‖f x‖ :=
  (norm_integral_le_integral_norm _).trans_eq (by
    congr 1; ext x; rw [norm_mul, norm_exp_neg_two_pi_I, one_mul])

/-- Pointwise decay bound for `fourier2 g` of `g ∈ C_c^4`. -/
lemma fourier2_decay_bound {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 4 g) (hsupp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ × ℝ,
      ‖fourier2 g ξ‖ ≤ M / ((1 + (2 * Real.pi * ξ.1) ^ 2) * (1 + (2 * Real.pi * ξ.2) ^ 2)) := by
  have h1 : ContDiff ℝ 3 (d1C g) := contDiff_d1C (n := 3) hg
  have h11 : ContDiff ℝ 2 (d1C (d1C g)) := contDiff_d1C (n := 2) h1
  have h2 : ContDiff ℝ 3 (d2C g) := contDiff_d2C (n := 3) hg
  have h112 : ContDiff ℝ 1 (d2C (d1C (d1C g))) := contDiff_d2C (n := 1) h11
  have hs11 := hasCompactSupport_d1C (hasCompactSupport_d1C hsupp)
  refine ⟨(∫ x, ‖g x‖) + (∫ x, ‖d1C (d1C g) x‖) + (∫ x, ‖d2C (d2C g) x‖) + (∫ x, ‖d2C (d2C (d1C (d1C g))) x‖),
    add_nonneg (add_nonneg (add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)) (integral_nonneg fun _ => norm_nonneg _), fun ξ => ?_⟩
  have ha := fourier2_d1C (h1.of_le (by norm_num)) (hasCompactSupport_d1C hsupp) ξ
  rw [fourier2_d1C (hg.of_le (by norm_num)) hsupp ξ] at ha
  have hb := fourier2_d2C (h2.of_le (by norm_num)) (hasCompactSupport_d2C hsupp) ξ
  rw [fourier2_d2C (hg.of_le (by norm_num)) hsupp ξ] at hb
  have hab := fourier2_d2C h112 (hasCompactSupport_d2C hs11) ξ
  rw [fourier2_d2C (h11.of_le (by norm_num)) hs11 ξ, ha] at hab
  have hna := norm_fourier2_le (d1C (d1C g)) ξ; rw [ha] at hna
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hna
  have hnb := norm_fourier2_le (d2C (d2C g)) ξ; rw [hb] at hnb
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hnb
  have hnab := norm_fourier2_le (d2C (d2C (d1C (d1C g)))) ξ; rw [hab] at hnab
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hnab
  have h1s : |ξ.1| * |ξ.1| = ξ.1 ^ 2 := by rw [← sq, sq_abs]
  have h2s : |ξ.2| * |ξ.2| = ξ.2 ^ 2 := by rw [← sq, sq_abs]
  have hnorm_a : (2 * Real.pi * ξ.1) ^ 2 * ‖fourier2 g ξ‖ ≤ ∫ x, ‖d1C (d1C g) x‖ := by
    rwa [show 2 * Real.pi * |ξ.1| * (2 * Real.pi * |ξ.1| * ‖fourier2 g ξ‖) = (2 * Real.pi * ξ.1) ^ 2 * ‖fourier2 g ξ‖ by
      calc 2 * Real.pi * |ξ.1| * (2 * Real.pi * |ξ.1| * ‖fourier2 g ξ‖)
          = (2 * Real.pi) ^ 2 * (|ξ.1| * |ξ.1|) * ‖fourier2 g ξ‖ := by ring
        _ = (2 * Real.pi * ξ.1) ^ 2 * ‖fourier2 g ξ‖ := by rw [h1s]; ring] at hna
  have hnorm_b : (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ ≤ ∫ x, ‖d2C (d2C g) x‖ := by
    rwa [show 2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.2| * ‖fourier2 g ξ‖) = (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ by
      calc 2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.2| * ‖fourier2 g ξ‖)
          = (2 * Real.pi) ^ 2 * (|ξ.2| * |ξ.2|) * ‖fourier2 g ξ‖ := by ring
        _ = (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ := by rw [h2s]; ring] at hnb
  have hnorm_ab : (2 * Real.pi * ξ.1) ^ 2 * (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ ≤
      ∫ x, ‖d2C (d2C (d1C (d1C g))) x‖ := by
    rwa [show 2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.1| * (2 * Real.pi * |ξ.1| * ‖fourier2 g ξ‖))) =
      (2 * Real.pi * ξ.1) ^ 2 * (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ by
      calc 2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.2| * (2 * Real.pi * |ξ.1| * (2 * Real.pi * |ξ.1| * ‖fourier2 g ξ‖)))
          = (2 * Real.pi) ^ 4 * (|ξ.1| * |ξ.1|) * (|ξ.2| * |ξ.2|) * ‖fourier2 g ξ‖ := by ring
        _ = (2 * Real.pi * ξ.1) ^ 2 * (2 * Real.pi * ξ.2) ^ 2 * ‖fourier2 g ξ‖ := by rw [h1s, h2s]; ring] at hnab
  have hnorm_0 : ‖fourier2 g ξ‖ ≤ ∫ x, ‖g x‖ := norm_fourier2_le g ξ
  rw [le_div_iff₀ (by positivity)]; nlinarith

lemma continuous_fourier2 {g : ℝ × ℝ → ℂ} (hgc : Continuous g) (hsupp : HasCompactSupport g) :
    Continuous (fourier2 g) :=
  continuous_of_dominated (bound := fun x : ℝ × ℝ => ‖g x‖)
    (fun ξ => (integrable_exp_mul_2d hgc hsupp ξ).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun x => by rw [norm_mul, norm_exp_neg_two_pi_I, one_mul])
    (hgc.norm.integrable_of_hasCompactSupport hsupp.norm)
    (ae_of_all _ fun x => (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).mul continuous_const)

lemma integrable_inv_one_add_twopi_sq : Integrable (fun t : ℝ => (1 + (2 * Real.pi * t) ^ 2)⁻¹) volume := by
  simpa [Function.comp] using integrable_inv_one_add_sq.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)

lemma integrable_fourier2 {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 4 g) (hsupp : HasCompactSupport g) :
    Integrable (fourier2 g) volume := by
  obtain ⟨M, _, hM⟩ := fourier2_decay_bound hg hsupp
  have hprod : Integrable (fun ξ : ℝ × ℝ => M / ((1 + (2 * Real.pi * ξ.1) ^ 2) * (1 + (2 * Real.pi * ξ.2) ^ 2))) volume := by
    have hEq : (fun ξ : ℝ × ℝ => M / ((1 + (2 * Real.pi * ξ.1) ^ 2) * (1 + (2 * Real.pi * ξ.2) ^ 2))) =
        fun ξ : ℝ × ℝ => M * ((1 + (2 * Real.pi * ξ.1) ^ 2)⁻¹ * (1 + (2 * Real.pi * ξ.2) ^ 2)⁻¹) := by ext ξ; field_simp
    rw [hEq, Measure.volume_eq_prod]
    exact (integrable_inv_one_add_twopi_sq.prod_mul integrable_inv_one_add_twopi_sq).const_mul M
  exact hprod.mono' (continuous_fourier2 hg.continuous hsupp).aestronglyMeasurable (ae_of_all _ hM)

/-- 1D `C_c^2` functions have integrable 1D Fourier transform. -/
lemma integrable_fourier_1d {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) :
    Integrable (𝓕 f) volume := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hbound : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ ((∫ t, ‖f t‖) + (∫ t, ‖deriv (deriv f) t‖)) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := fun ξ => by
    have h0 : ‖𝓕 f ξ‖ ≤ ∫ t, ‖f t‖ := by
      rw [fourierIntegral_eq_exp]
      exact (norm_integral_le_integral_norm _).trans_eq (by congr 1; ext t; rw [norm_mul, norm_exp_neg_two_pi_I, one_mul])
    have h2eq : 𝓕 (deriv (deriv f)) ξ = (2 * Real.pi * Complex.I * (ξ : ℂ)) * ((2 * Real.pi * Complex.I * (ξ : ℂ)) * 𝓕 f ξ) := by
      rw [fourierIntegral_eq_exp, integral_exp_mul_deriv h1 hsupp.deriv ξ,
          integral_exp_mul_deriv (hf.of_le (by norm_num)) hsupp ξ, ← fourierIntegral_eq_exp]
    have h2n : ‖𝓕 (deriv (deriv f)) ξ‖ ≤ ∫ t, ‖deriv (deriv f) t‖ := by
      rw [fourierIntegral_eq_exp]
      exact (norm_integral_le_integral_norm _).trans_eq (by congr 1; ext t; rw [norm_mul, norm_exp_neg_two_pi_I, one_mul])
    rw [h2eq] at h2n
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at h2n
    have hs : |ξ| * |ξ| = ξ ^ 2 := by rw [← sq, sq_abs]
    have hsq : (2 * Real.pi * ξ) ^ 2 * ‖𝓕 f ξ‖ ≤ ∫ t, ‖deriv (deriv f) t‖ := by
      rwa [show 2 * Real.pi * |ξ| * (2 * Real.pi * |ξ| * ‖𝓕 f ξ‖) = (2 * Real.pi * ξ) ^ 2 * ‖𝓕 f ξ‖ by
        calc 2 * Real.pi * |ξ| * (2 * Real.pi * |ξ| * ‖𝓕 f ξ‖)
            = (2 * Real.pi) ^ 2 * (|ξ| * |ξ|) * ‖𝓕 f ξ‖ := by ring
          _ = (2 * Real.pi * ξ) ^ 2 * ‖𝓕 f ξ‖ := by rw [hs]; ring] at h2n
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have hcont : Continuous (𝓕 f) := by
    rw [show 𝓕 f = fun ξ => ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((t * ξ : ℝ) : ℂ)) * f t from
      funext (fourierIntegral_eq_exp f)]
    exact continuous_of_dominated (bound := fun t : ℝ => ‖f t‖)
      (fun ξ => ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul hf.continuous).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun t => by rw [norm_mul, norm_exp_neg_two_pi_I, one_mul])
      (hf.continuous.norm.integrable_of_hasCompactSupport hsupp.norm)
      (ae_of_all _ fun t => (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).mul continuous_const)
  exact (integrable_inv_one_add_twopi_sq.const_mul _).mono' hcont.aestronglyMeasurable (ae_of_all _ hbound)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
