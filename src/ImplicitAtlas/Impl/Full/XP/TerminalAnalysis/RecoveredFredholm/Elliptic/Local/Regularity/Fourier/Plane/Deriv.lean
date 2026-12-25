import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Defs

/-!
# The derivative rule for the plane Fourier transform

For a smooth compactly supported real function `v` on the tangent plane, the Fourier transform of
the directional derivative along `planeDir d` is `2πi ξ_d` times the Fourier transform of `v`
(Folland, *Real Analysis*, Theorem 8.22; Pardon, Appendix B.5.2, p. 146).
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open scoped FourierTransform

/-- `planeFourier` is the Mathlib Fourier integral of the complexification. -/
lemma planeFourier_eq_fourierIntegral (v : PlaneCoord → ℝ) (ξ : PlaneCoord) :
    planeFourier v ξ = 𝓕 (fun x => (v x : ℂ)) ξ := by
  rw [Real.fourierIntegral_eq']
  unfold planeFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h : (inner x ξ : ℝ) = ∑ d, x d * ξ d := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [mul_comm]
  simp only [h, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The plane Fourier transform turns a directional derivative into multiplication by
`2πi ξ_d`. -/
theorem planeFourier_fderiv {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) (d : Fin 2) (ξ : PlaneCoord) :
    planeFourier (fun x => fderiv ℝ v x (planeDir d)) ξ =
      ((2 * π : ℝ) : ℂ) * Complex.I * ((ξ d : ℝ) : ℂ) * planeFourier v ξ := by
  have h1 : ContDiff ℝ 1 v := by exact_mod_cast hv 1
  set f : PlaneCoord → ℂ := fun x => (v x : ℂ) with hfdef
  have hf1 : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp h1
  have hfs : HasCompactSupport f := hs.comp_left Complex.ofReal_zero
  have hf : Integrable f := hf1.continuous.integrable_of_hasCompactSupport hfs
  have hd : Differentiable ℝ f := hf1.differentiable le_rfl
  have hf' : Integrable (fderiv ℝ f) :=
    (hf1.continuous_fderiv le_rfl).integrable_of_hasCompactSupport (hfs.fderiv ℝ)
  have hder : (fun x => fderiv ℝ f x (planeDir d)) =
      fun x => ((fderiv ℝ v x (planeDir d) : ℝ) : ℂ) := by
    funext x
    have h : HasFDerivAt f (Complex.ofRealCLM.comp (fderiv ℝ v x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (h1.differentiable le_rfl x).hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [planeFourier_eq_fourierIntegral, planeFourier_eq_fourierIntegral, ← hder, ← hfdef,
    ← Real.fourierIntegral_continuousLinearMap_apply hf', Real.fourierIntegral_fderiv hf hd hf']
  have hin : (inner ξ (planeDir d) : ℝ) = ξ d := by
    simp [planeDir, EuclideanSpace.inner_single_right]
  simp only [VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply, innerSL_apply,
    hin, neg_smul, smul_neg, neg_neg, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
