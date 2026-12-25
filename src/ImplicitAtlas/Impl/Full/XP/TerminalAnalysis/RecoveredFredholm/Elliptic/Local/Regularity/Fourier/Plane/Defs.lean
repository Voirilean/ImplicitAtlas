import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic

/-!
# The Fourier transform on the tangent plane: definitions and elementary API

This module is the plane analogue of
`ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic`
and introduces, with the unitary normalisation,

* `planeFourier`: the Fourier transform `v̂(ξ) = ∫ x, exp (-2πi ⟨x, ξ⟩) v(x) dx` of a real
  function `v` on the tangent plane `PlaneCoord = EuclideanSpace ℝ (Fin 2)`;
* `planePt`: the point of the plane with coordinates `a` (along `planeDir 0`) and `b`
  (along `planeDir 1`).

The elementary API consists of additivity on `L¹` (`planeFourier_add`), compatibility with
scalar multiplication (`planeFourier_const_mul`) and the integrability of the complexification
of a continuous compactly supported function (`integrable_coe_of_compact_support`).  As in the
one-dimensional case, the Bochner integral of a non-integrable function vanishes by definition,
so `planeFourier_add` needs genuine `L¹` hypotheses.

## Main results

- `planeFourier_add`: `v̂ + ŵ = (v + w)̂` for integrable `v`, `w`.
- `planeFourier_const_mul`: `(c v)̂ = c v̂`.
- `integrable_coe_of_compact_support`: a continuous compactly supported `v : PlaneCoord → ℝ`
  has integrable complexification.
- `verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_BASIC`: the elementary API of `fourier1D` and of
  `planeFourier` gathered in one statement.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL

/-! ### Definitions -/

/-- The Fourier transform on the tangent plane with the unitary normalisation,
`planeFourier v ξ = ∫ x, exp (-2πi ∑ d, x d * ξ d) • (v x : ℂ)`. -/
noncomputable def planeFourier (v : PlaneCoord → ℝ) (ξ : PlaneCoord) : ℂ :=
  ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ)) * (v x : ℂ) ∂volume

/-- The point of the plane with coordinate `a` along `planeDir 0` and coordinate `b` along
`planeDir 1`. -/
noncomputable def planePt (a b : ℝ) : PlaneCoord := a • planeDir 0 + b • planeDir 1

/-! ### The kernel -/

/-- The plane Fourier kernel `exp (-2πi ⟨x, ξ⟩)` written with a purely imaginary exponent. -/
lemma planeFourierKernel_exp_I (x ξ : PlaneCoord) :
    Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))
      = Complex.exp (((-2 : ℝ) * π * (∑ d, x d * ξ d) : ℝ) * Complex.I) := by
  congr 1; push_cast; ring

/-- The plane Fourier kernel has modulus one. -/
@[simp] lemma norm_planeFourierKernel (x ξ : PlaneCoord) :
    ‖Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))‖ = 1 := by
  rw [planeFourierKernel_exp_I, Complex.norm_exp_ofReal_mul_I]

/-- Coordinate evaluation on the plane is continuous. -/
lemma continuous_planeCoord_apply (d : Fin 2) : Continuous (fun x : PlaneCoord => x d) :=
  (EuclideanSpace.proj d).continuous

/-- The plane Fourier kernel is continuous in the variable `x`. -/
lemma continuous_planeFourierKernel (ξ : PlaneCoord) :
    Continuous (fun x : PlaneCoord =>
      Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))) := by
  have hsum : Continuous (fun x : PlaneCoord => (∑ d, x d * ξ d : ℝ)) :=
    continuous_finset_sum _ fun d _ =>
      (continuous_planeCoord_apply d).mul (continuous_const : Continuous (fun _ : PlaneCoord => ξ d))
  have hcast : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
  have hconst : Continuous (fun _ : PlaneCoord => ((-2 : ℝ) * π : ℂ) * Complex.I) := continuous_const
  exact Complex.continuous_exp.comp (hconst.mul (hcast.comp hsum))

/-- Multiplication by the unit-modulus kernel preserves integrability. -/
lemma integrable_planeFourier_integrand {u : PlaneCoord → ℂ} (hu : Integrable u volume)
    (ξ : PlaneCoord) :
    Integrable (fun x =>
      Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ)) * u x) volume := by
  refine hu.bdd_mul (continuous_planeFourierKernel ξ).measurable.aestronglyMeasurable
    ⟨1, fun x => ?_⟩
  rw [norm_planeFourierKernel]

/-- A continuous compactly supported real function on the plane is integrable. -/
lemma integrable_of_compact_support {v : PlaneCoord → ℝ} (hv : Continuous v)
    (hs : HasCompactSupport v) : Integrable (fun x => (v x : ℂ)) volume := by
  -- `v` is bounded on its (compact) topological support `closure (support v)`; the constant
  -- `max C 0` (nonnegative) is integrable on that compact set since Lebesgue is finite there.
  obtain ⟨C, hC⟩ := IsCompact.bddAbove_image hs hv.norm.continuousOn
  have hC' : ∀ y ∈ (fun x => ‖v x‖) '' closure (Function.support v), y ≤ C := hC
  have hI : MeasureTheory.IntegrableOn (fun _ : PlaneCoord => (max C 0 : ℝ))
      (closure (Function.support v)) volume :=
    MeasureTheory.integrableOn_const.2 (Or.inr (IsCompact.measure_lt_top hs))
  have hint : Integrable
      ((closure (Function.support v)).indicator (fun _ => (max C 0 : ℝ))) volume := by
    refine (MeasureTheory.integrable_indicator_iff isClosed_closure.measurableSet).2 hI
  have hbound : ∀ x : PlaneCoord, ‖(v x : ℂ)‖ ≤
      (closure (Function.support v)).indicator (fun _ => (max C 0 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ closure (Function.support v)
    · rw [Set.indicator_of_mem hx]
      have hvx : ‖(v x : ℂ)‖ = ‖v x‖ := by
        rw [Complex.norm_eq_abs, Complex.abs_ofReal, Real.norm_eq_abs]
      rw [hvx]
      exact le_trans (hC' _ (Set.mem_image_of_mem _ hx)) (le_max_left C 0)
    · rw [Set.indicator_of_not_mem hx]
      have hzero : v x = 0 := by
        by_contra hne
        exact hx (mem_closure_iff_nhds.2 fun t ht => ⟨x, mem_of_mem_nhds ht, hne⟩)
      simp [hzero]
  exact MeasureTheory.Integrable.mono' hint
    (Complex.continuous_ofReal.comp hv).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The complexification of a continuous compactly supported real function on the plane is
integrable. -/
theorem integrable_coe_of_compact_support {v : PlaneCoord → ℝ} (hv : Continuous v)
    (hs : HasCompactSupport v) : Integrable (fun x => (v x : ℂ)) volume :=
  integrable_of_compact_support hv hs

/-! ### The elementary API -/

/-- The plane Fourier transform is additive on `L¹`: both functions are integrable. -/
theorem planeFourier_add (v w : PlaneCoord → ℝ) (ξ : PlaneCoord) (hv : Integrable v volume)
    (hw : Integrable w volume) : planeFourier (v + w) ξ = planeFourier v ξ + planeFourier w ξ := by
  simp only [planeFourier, Pi.add_apply]
  have h : ∀ x : PlaneCoord, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))
        * ((v x + w x : ℝ) : ℂ)
      = Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ)) * (v x : ℂ)
        + Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ)) * (w x : ℂ) := by
    intro x; push_cast; ring
  simp only [h]
  exact MeasureTheory.integral_add
    (integrable_planeFourier_integrand (Integrable.ofReal hv) ξ)
    (integrable_planeFourier_integrand (Integrable.ofReal hw) ξ)

/-- The plane Fourier transform is homogeneous of degree one. -/
theorem planeFourier_const_mul (c : ℝ) (v : PlaneCoord → ℝ) (ξ : PlaneCoord) :
    planeFourier (fun x => c * v x) ξ = (c : ℂ) * planeFourier v ξ := by
  simp only [planeFourier]
  have h : ∀ x : PlaneCoord, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))
        * ((c * v x : ℝ) : ℂ)
      = (c : ℂ) • (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ))
          * (v x : ℂ)) := by
    intro x; rw [smul_eq_mul]; push_cast; ring
  simp only [h]
  rw [MeasureTheory.integral_smul, smul_eq_mul]

/-! ### Assembly of the elementary API -/

/-- The elementary API of the one-dimensional and of the plane Fourier transform gathered in one
statement: linearity, reflection, conjugation, and the `L¹` bounds of Folland, *Real Analysis*,
Theorem 8.22 (`f̂` bounded and continuous for `f ∈ L¹`).  This is the base of the Fourier
analysis used in the local elliptic regularity argument (Pardon, Appendix B.5.2, p. 146). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_BASIC :
    (∀ (f g : ℝ → ℂ) (ξ : ℝ), Integrable f volume → Integrable g volume →
      fourier1D (f + g) ξ = fourier1D f ξ + fourier1D g ξ) ∧
    (∀ (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ), fourier1D (fun x => c * f x) ξ = c * fourier1D f ξ) ∧
    (∀ (f : ℝ → ℂ) (ξ : ℝ), fourier1D (fun x => f (-x)) ξ = fourier1D f (-ξ)) ∧
    (∀ (f : ℝ → ℂ) (ξ : ℝ),
      fourier1D (fun x => starRingEnd ℂ (f x)) ξ = starRingEnd ℂ (fourier1D f (-ξ))) ∧
    (∀ (f : ℝ → ℂ), Integrable f volume → Continuous (fourier1D f)) ∧
    (∀ (f : ℝ → ℂ), Integrable f volume → ∀ ξ : ℝ, ‖fourier1D f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume) ∧
    (∀ (v w : PlaneCoord → ℝ) (ξ : PlaneCoord),
      Integrable v volume → Integrable w volume →
      planeFourier (v + w) ξ = planeFourier v ξ + planeFourier w ξ) ∧
    (∀ (c : ℝ) (v : PlaneCoord → ℝ) (ξ : PlaneCoord),
      planeFourier (fun x => c * v x) ξ = (c : ℂ) * planeFourier v ξ) ∧
    (∀ (v : PlaneCoord → ℝ), Continuous v → HasCompactSupport v →
      Integrable (fun x => (v x : ℂ)) volume) :=
  ⟨fourier1D_add, fourier1D_const_mul, fourier1D_comp_neg, fourier1D_conj, fun f hf => continuous_fourier1D hf,
    fun f hf ξ => norm_fourier1D_le hf ξ, planeFourier_add, planeFourier_const_mul,
    fun v hv hs => integrable_coe_of_compact_support hv hs⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
