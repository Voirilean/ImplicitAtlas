import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Gauss
noncomputable section
open MeasureTheory Real
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

private def K (ξ x : ℝ) : ℂ := Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ))
private theorem K_add (ξ x y : ℝ) : K ξ (x+y) = K ξ x * K ξ y := by
  unfold K
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
private theorem K_norm (ξ x : ℝ) : ‖K ξ x‖ = 1 := norm_fourier1DKernel x ξ
private theorem K_cont (ξ : ℝ) : Continuous (K ξ) := continuous_fourier1DKernel_left ξ
private theorem K_cont_freq (x : ℝ) : Continuous (fun ξ => K ξ x) := continuous_fourier1DKernel_right x
private theorem K_mul_integrable {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) : Integrable (fun x => K ξ x * f x) volume := integrable_fourier1D_integrand hf ξ
private theorem convEq (f g : ℝ → ℂ) : conv1D f g = convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  rw [convolution_eq_swap]
  rfl

theorem conv1D_integrable {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) : Integrable (conv1D f g) volume := by
  rw [convEq]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg

private theorem twist_conv (f g : ℝ → ℂ) (ξ x : ℝ) :
    K ξ x * conv1D f g x = conv1D (fun y => K ξ y * f y) (fun y => K ξ y * g y) x := by
  unfold conv1D
  rw [← integral_mul_left]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [show K ξ x = K ξ (x-y) * K ξ y from by rw [← K_add]; congr 1; ring]
  ring

theorem fourier1D_conv {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) (ξ : ℝ) :
    fourier1D (conv1D f g) ξ = fourier1D f ξ * fourier1D g ξ := by
  change (∫ x, K ξ x * conv1D f g x) = (∫ x, K ξ x * f x) * ∫ x, K ξ x * g x
  simp only [twist_conv]
  simp only [convEq]
  exact integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (K_mul_integrable hf ξ) (K_mul_integrable hg ξ)

private theorem H_int (t : ℝ) (ht : 0 < t) : Integrable (fun ξ => (gaussH t ξ : ℂ)) volume := by
  have h : Integrable (gaussH t) volume := by
    change Integrable (fun x : ℝ => Real.exp (-(4 * π ^ 2 * t * x ^ 2))) volume
    convert integrable_exp_neg_mul_sq (by positivity : 0 < 4 * π ^ 2 * t) using 1
    funext y
    congr 1
    ring
  have hm : AEStronglyMeasurable (fun ξ => (gaussH t ξ : ℂ)) volume := by
    apply Continuous.aestronglyMeasurable
    unfold gaussH
    fun_prop
  exact h.mono' hm (Filter.Eventually.of_forall fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gaussH t x from (Real.exp_pos _).le)])

private theorem K_swap (ξ y : ℝ) : K ξ y = K y ξ := by
  unfold K
  congr 1
  push_cast
  ring
private theorem K_positive (x ξ : ℝ) :
    Complex.exp (((2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) = K ξ (-x) := by
  unfold K
  congr 1
  push_cast
  ring
private theorem gaussian_reflect (t z : ℝ) : gaussK t (-z) = gaussK t z := by simp [gaussK]

theorem conv1D_gauss {f : ℝ → ℂ} (hf : Integrable f volume) (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ∫ ξ, fourier1D f ξ * (gaussH t ξ : ℂ) *
      Complex.exp (((2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) ∂volume
      = conv1D f (fun y => (gaussK t y : ℂ)) x := by
  let V : ℝ × ℝ → ℂ := fun p => K p.1 (p.2-x) * (f p.2 * (gaussH t p.1 : ℂ))
  have hv : Integrable V ((volume : Measure ℝ).prod volume) := by
    have hbase : Integrable (fun p : ℝ × ℝ => (gaussH t p.1 : ℂ) * f p.2) (volume.prod volume) := (H_int t ht).prod_mul hf
    have hker : Continuous (fun p : ℝ × ℝ => K p.1 (p.2-x)) := by unfold K; fun_prop
    have hint := hbase.bdd_mul hker.aestronglyMeasurable ⟨1, fun p => by rw [K_norm]⟩
    convert hint using 1
    funext p; dsimp [V]; ring
  have hv' : Integrable (fun p : ℝ × ℝ => V p.swap) (volume.prod volume) := hv.swap
  have left : (∫ ξ, fourier1D f ξ * (gaussH t ξ : ℂ) * Complex.exp (((2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) ∂volume) = ∫ ξ, ∫ y, V (ξ,y) := by
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [K_positive]
    change (∫ y, K ξ y * f y) * (gaussH t ξ : ℂ) * K ξ (-x) = _
    rw [← integral_mul_right, ← integral_mul_right]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [V]
    rw [sub_eq_add_neg, K_add]
    ring
  have right : (∫ y, ∫ ξ, V (ξ,y)) = conv1D f (fun y => (gaussK t y : ℂ)) x := by
    rw [convEq, convolution_def]
    apply integral_congr_ae
    filter_upwards [] with y
    have he : ∫ ξ, V (ξ,y) = f y * fourier1D (fun z => (gaussH t z : ℂ)) (y-x) := by
      change (∫ ξ, V (ξ,y)) = f y * ∫ ξ, K (y-x) ξ * (gaussH t ξ : ℂ)
      rw [← integral_mul_left]
      apply integral_congr_ae
      filter_upwards [] with ξ
      change K ξ (y-x) * (f y * (gaussH t ξ : ℂ)) = f y * (K (y-x) ξ * (gaussH t ξ : ℂ))
      rw [K_swap ξ (y-x)]
      ring
    rw [he, fourier1D_gaussH t ht, ← gaussian_reflect t (x-y), neg_sub]
    rfl
  rw [left, ← integral_prod V hv, ← integral_prod_swap V, integral_prod _ hv']
  exact right
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
