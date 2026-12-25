import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic
noncomputable section
open MeasureTheory Real
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

def gaussK (t : ℝ) (x : ℝ) : ℝ := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2 / (4 * t)))
def gaussH (t : ℝ) (ξ : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * t * ξ ^ 2))

private theorem realGaussFourier (b : ℝ) (hb : 0 < b) (ξ : ℝ) :
    fourier1D (fun x => (Real.exp (-b * x ^ 2) : ℂ)) ξ =
      ((Real.sqrt (π / b) * Real.exp (-(π ^ 2 * ξ ^ 2 / b)) : ℝ) : ℂ) := by
  have h : 0 < (b : ℂ).re := by simpa using hb
  have he := fourierIntegral_gaussian h ((-2 : ℂ) * π * ξ)
  unfold fourier1D
  calc
    _ = ∫ x : ℝ, Complex.exp (Complex.I * ((-2 : ℂ) * π * ξ) * x) * Complex.exp (-(b : ℂ) * (x : ℂ)^2) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Complex.ofReal_exp]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    _ = _ := by
      rw [he]
      rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_cpow (div_nonneg pi_pos.le hb.le)]
      push_cast
      congr 1
      · congr 1
        have hn : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
        field_simp
        ring

private theorem sqrt_heat_inverse (t : ℝ) (ht : 0 < t) :
    Real.sqrt (π / (4 * π ^ 2 * t)) = (Real.sqrt (4 * π * t))⁻¹ := by
  have hp := pi_pos
  have h1 : 0 ≤ π / (4 * π ^ 2 * t) := by positivity
  have h2 : 0 < 4 * π * t := by positivity
  have hs := Real.sq_sqrt h1
  have hr := Real.sq_sqrt h2.le
  have hpos : 0 < Real.sqrt (4 * π * t) := Real.sqrt_pos.2 h2
  have hprod : (Real.sqrt (π / (4 * π ^ 2 * t)) * Real.sqrt (4 * π * t)) ^ 2 = 1 := by
    rw [mul_pow, hs, hr]
    field_simp
    ring
  have hnon : 0 ≤ Real.sqrt (π / (4 * π ^ 2 * t)) * Real.sqrt (4 * π * t) := by positivity
  have hprod1 : Real.sqrt (π / (4 * π ^ 2 * t)) * Real.sqrt (4 * π * t) = 1 := by nlinarith
  rw [← one_div]
  exact (eq_div_iff hpos.ne').2 hprod1

private theorem sqrt_heat_mass (t : ℝ) (ht : 0 < t) :
    Real.sqrt (π / (1 / (4 * t))) = Real.sqrt (4 * π * t) := by
  congr 1
  field_simp
  ring

 theorem fourier1D_gauss_self (ξ : ℝ) : fourier1D (fun x => (Real.exp (-(Real.pi * x ^ 2)) : ℂ)) ξ = (Real.exp (-(Real.pi * ξ ^ 2)) : ℂ) := by
  have he := realGaussFourier π pi_pos ξ
  simp only [neg_mul] at he
  have hr : π ^ 2 * ξ ^ 2 / π = π * ξ ^ 2 := by field_simp; ring
  rw [div_self pi_pos.ne', Real.sqrt_one, one_mul, hr] at he
  exact he

 theorem fourier1D_gaussH (t : ℝ) (ht : 0 < t) (ξ : ℝ) : fourier1D (fun x => (gaussH t x : ℂ)) ξ = gaussK t ξ := by
  have he := realGaussFourier (4 * π ^ 2 * t) (by positivity) ξ
  have hr : π ^ 2 * ξ ^ 2 / (4 * π ^ 2 * t) = ξ ^ 2 / (4 * t) := by field_simp; ring
  rw [sqrt_heat_inverse t ht, hr] at he
  simpa [gaussH, gaussK, neg_mul] using he

 theorem fourier1D_gaussK (t : ℝ) (ht : 0 < t) (ξ : ℝ) : fourier1D (fun x => (gaussK t x : ℂ)) ξ = gaussH t ξ := by
  have hp : 0 < Real.sqrt (4 * π * t) := by positivity
  have hb : 0 < 1 / (4 * t) := by positivity
  have he := realGaussFourier (1 / (4 * t)) hb ξ
  have harg (x : ℝ) : -(x ^ 2 / (4 * t)) = -(1 / (4 * t)) * x ^ 2 := by ring
  have hr : π ^ 2 * ξ ^ 2 / (1 / (4 * t)) = 4 * π ^ 2 * t * ξ ^ 2 := by field_simp; ring
  rw [sqrt_heat_mass t ht, hr] at he
  simp only [gaussK, harg, Complex.ofReal_mul, Complex.ofReal_inv, fourier1D_const_mul, he, gaussH]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp.ne' : ((Real.sqrt (4 * π * t) : ℝ) : ℂ) ≠ 0), one_mul]

 theorem integral_gaussK (t : ℝ) (ht : 0 < t) : ∫ x, gaussK t x ∂volume = 1 := by
  have harg (x : ℝ) : -(x ^ 2 / (4 * t)) = -(1 / (4 * t)) * x ^ 2 := by ring
  simp only [gaussK, harg, integral_mul_left, integral_gaussian, sqrt_heat_mass t ht]
  exact inv_mul_cancel₀ (by positivity)

 theorem integrable_gaussK (t : ℝ) (ht : 0 < t) : Integrable (gaussK t) volume := by
  have harg (x : ℝ) : -(x ^ 2 / (4 * t)) = -(1 / (4 * t)) * x ^ 2 := by ring
  change Integrable (fun x => (Real.sqrt (4 * π * t))⁻¹ * Real.exp (-(x ^ 2 / (4 * t)))) volume
  simp only [harg]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).const_mul _

 theorem gaussK_scale (t : ℝ) (ht : 0 < t) (x : ℝ) : gaussK t x = (Real.sqrt t)⁻¹ * gaussK 1 (x / Real.sqrt t) := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have harg : -((x / Real.sqrt t)^2 / (4 * 1)) = -(x^2 / (4*t)) := by
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  unfold gaussK
  rw [harg, Real.sqrt_mul (by positivity : 0 ≤ 4 * π)]
  simp only [mul_one, mul_inv_rev]
  ring

 theorem gaussK_nonneg (t : ℝ) (x : ℝ) : 0 ≤ gaussK t x := by
  unfold gaussK
  positivity
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
