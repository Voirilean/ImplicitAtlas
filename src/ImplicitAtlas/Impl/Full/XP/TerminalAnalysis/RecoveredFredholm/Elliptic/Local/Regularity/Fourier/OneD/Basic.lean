import Mathlib

/-!
# The one-dimensional Fourier transform: elementary API

This module is the base of the Fourier analysis used in the local elliptic regularity
argument (Pardon, *An algebraic approach to virtual fundamental cycles*, Appendix B.5.2,
p. 146).  It introduces, with the unitary normalisation,

* `fourier1D`: the Fourier transform `f̂(ξ) = ∫ x, exp (-2πi xξ) f(x) dx` on the line;
* `conv1D`: the convolution `(f * g)(x) = ∫ y, f (x - y) g (y) dy`;
* the elementary API of `fourier1D`: additivity on `L¹` (`fourier1D_add`), compatibility
  with scalar multiplication (`fourier1D_const_mul`), reflection (`fourier1D_comp_neg`),
  conjugation (`fourier1D_conj`), and the `L¹` bounds of Folland, *Real Analysis*, Theorem 8.22
  (`continuous_fourier1D`, `norm_fourier1D_le`).

The Bochner integral of a non-integrable function is by definition zero, so additivity of the
transform needs genuine `L¹` hypotheses: `fourier1D_add` assumes `Integrable f volume` and
`Integrable g volume`.  The remaining identities hold for arbitrary functions, because
multiplication by a scalar, reflection and conjugation commute with the integral without
integrability assumptions.

## Main results

- `fourier1D_add`, `fourier1D_const_mul`, `fourier1D_comp_neg`, `fourier1D_conj`: the elementary
  algebraic identities.
- `continuous_fourier1D`: `f̂` is continuous for `f ∈ L¹`.
- `norm_fourier1D_le`: `‖f̂(ξ)‖ ≤ ‖f‖₁`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real

/-! ### Definitions -/

/-- The one-dimensional Fourier transform with the unitary normalisation,
`fourier1D f ξ = ∫ x, exp (-2πi xξ) • f x`. -/
noncomputable def fourier1D (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x

/-- The convolution of two complex-valued functions on the line. -/
noncomputable def conv1D (f g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, f (x - y) * g y

/-! ### The kernel -/

/-- The Fourier kernel `exp (-2πi xξ)` written with a purely imaginary exponent. -/
lemma fourier1DKernel_exp_I (x ξ : ℝ) :
    Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ))
      = Complex.exp (((-2 : ℝ) * π * (x * ξ) : ℝ) * Complex.I) := by
  congr 1; push_cast; ring

/-- The Fourier kernel has modulus one. -/
@[simp] lemma norm_fourier1DKernel (x ξ : ℝ) :
    ‖Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ))‖ = 1 := by
  rw [fourier1DKernel_exp_I, Complex.norm_exp_ofReal_mul_I]

/-- The Fourier kernel is continuous in the variable `x`. -/
lemma continuous_fourier1DKernel_left (ξ : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ))) := by
  fun_prop

/-- The Fourier kernel is continuous in the frequency variable `ξ`. -/
lemma continuous_fourier1DKernel_right (x : ℝ) :
    Continuous (fun ξ : ℝ => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ))) := by
  fun_prop

/-- Multiplication by the unit-modulus kernel preserves integrability. -/
lemma integrable_fourier1D_integrand {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun x => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x)
      volume := by
  refine hf.bdd_mul (continuous_fourier1DKernel_left ξ).measurable.aestronglyMeasurable
    ⟨1, fun x => ?_⟩
  rw [norm_fourier1DKernel]

/-! ### The elementary API -/

/-- The Fourier transform is additive on `L¹`: both functions are integrable. -/
theorem fourier1D_add (f g : ℝ → ℂ) (ξ : ℝ) (hf : Integrable f volume) (hg : Integrable g volume) :
    fourier1D (f + g) ξ = fourier1D f ξ + fourier1D g ξ := by
  simp only [fourier1D, Pi.add_apply, mul_add]
  exact MeasureTheory.integral_add (integrable_fourier1D_integrand hf ξ)
    (integrable_fourier1D_integrand hg ξ)

/-- The Fourier transform is homogeneous of degree one. -/
theorem fourier1D_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourier1D (fun x => c * f x) ξ = c * fourier1D f ξ := by
  have h : ∀ x : ℝ, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * (c * f x)
      = c • (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x) := by
    intro x; rw [smul_eq_mul]; ring
  simp only [fourier1D, h]
  rw [MeasureTheory.integral_smul, smul_eq_mul]

/-- Reflection in the variable corresponds to reflection in the frequency. -/
theorem fourier1D_comp_neg (f : ℝ → ℂ) (ξ : ℝ) :
    fourier1D (fun x => f (-x)) ξ = fourier1D f (-ξ) := by
  have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ => -x) volume volume :=
    MeasureTheory.Measure.measurePreserving_neg volume
  have hme : MeasurableEmbedding (fun x : ℝ => -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h1 : (fun x : ℝ => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f (-x))
      = fun x => (fun y => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((-y * ξ : ℝ) : ℂ)) * f y)
          (-x) := by
    funext x; dsimp only; rw [neg_neg]
  simp only [show fourier1D (fun x => f (-x)) ξ
      = ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f (-x) ∂volume from rfl,
    h1,
    show fourier1D f (-ξ)
      = ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)) * f x ∂volume from rfl]
  rw [MeasureTheory.MeasurePreserving.integral_comp hmp hme
    (fun y => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((-y * ξ : ℝ) : ℂ)) * f y)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((-y * ξ : ℝ) : ℂ)) * f y
    = Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((y * (-ξ) : ℝ) : ℂ)) * f y
  have hk : Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((-y * ξ : ℝ) : ℂ))
      = Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((y * (-ξ) : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hk]

/-- Complex conjugation corresponds to reflection in the frequency. -/
theorem fourier1D_conj (f : ℝ → ℂ) (ξ : ℝ) :
    fourier1D (fun x => starRingEnd ℂ (f x)) ξ = starRingEnd ℂ (fourier1D f (-ξ)) := by
  have hconj : starRingEnd ℂ
      (∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)) * f x ∂volume)
      = ∫ x, starRingEnd ℂ
          (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)) * f x) ∂volume :=
    Eq.symm integral_conj
  show ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * starRingEnd ℂ (f x)
      ∂volume
    = starRingEnd ℂ
      (∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)) * f x ∂volume)
  rw [hconj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hk : starRingEnd ℂ
      (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)))
      = Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  show Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * starRingEnd ℂ (f x)
      = starRingEnd ℂ
        (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * (-ξ) : ℝ) : ℂ)) * f x)
  rw [map_mul, hk]

/-- Folland, *Real Analysis*, Theorem 8.22 (a): the Fourier transform of an `L¹` function is
continuous. -/
theorem continuous_fourier1D {f : ℝ → ℂ} (hf : Integrable f volume) : Continuous (fourier1D f) := by
  have hb : ∀ ξ x, ‖Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x‖
      ≤ ‖f x‖ := by
    intro ξ x; rw [norm_mul, norm_fourier1DKernel, one_mul]
  show Continuous fun ξ =>
    ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x ∂volume
  refine MeasureTheory.continuous_of_dominated
    (F := fun ξ x => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x)
    (bound := fun x => ‖f x‖)
    (fun ξ => (integrable_fourier1D_integrand hf ξ).1)
    (fun ξ => Filter.Eventually.of_forall fun x => hb ξ x) hf.norm
    (Filter.Eventually.of_forall fun x => ?_)
  exact (continuous_fourier1DKernel_right x).mul continuous_const

/-- Folland, *Real Analysis*, Theorem 8.22 (b): the `L¹` bound `‖f̂(ξ)‖ ≤ ‖f‖₁`. -/
theorem norm_fourier1D_le {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    ‖fourier1D f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume := by
  have h : ∫ x, ‖Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) * f x‖ ∂volume
      = ∫ x, ‖f x‖ ∂volume := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, norm_fourier1DKernel, one_mul]
  simp only [fourier1D]
  rw [← h]
  exact MeasureTheory.norm_integral_le_integral_norm _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
