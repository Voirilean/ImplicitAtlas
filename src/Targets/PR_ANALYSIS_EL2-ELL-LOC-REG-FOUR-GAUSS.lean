import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Gauss

open MeasureTheory
open Real
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-GAUSS** · Explicit Fourier analysis of the Gaussian and of the
heat kernel family (Folland, Real Analysis, Thm 8.27; Grafakos, Classical Fourier Analysis, 2.2.11). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_GAUSS :
    (∀ ξ : ℝ, fourier1D (fun x => (Real.exp (-(Real.pi * x ^ 2)) : ℂ)) ξ =
      (Real.exp (-(Real.pi * ξ ^ 2)) : ℂ)) ∧
    (∀ (t : ℝ), 0 < t → ∀ ξ : ℝ, fourier1D (fun x => (gaussH t x : ℂ)) ξ = gaussK t ξ) ∧
    (∀ (t : ℝ), 0 < t → ∀ ξ : ℝ, fourier1D (fun x => (gaussK t x : ℂ)) ξ = gaussH t ξ) ∧
    (∀ t : ℝ, 0 < t → ∫ x, gaussK t x ∂volume = 1) ∧
    (∀ t : ℝ, 0 < t → Integrable (gaussK t) volume) ∧
    (∀ (t : ℝ), 0 < t → ∀ x : ℝ, gaussK t x = (Real.sqrt t)⁻¹ * gaussK 1 (x / Real.sqrt t)) ∧
    (∀ (t : ℝ) (x : ℝ), 0 ≤ gaussK t x) :=
  ⟨fourier1D_gauss_self, fourier1D_gaussH, fourier1D_gaussK, integral_gaussK, integrable_gaussK,
    gaussK_scale, gaussK_nonneg⟩
