import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Convolution

open MeasureTheory
open Real
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-CONV** · `L¹` algebra and convolution theorem for `fourier1D`,
together with the heat-kernel identity of Folland, Real Analysis, Thm 8.22 (d) and Thm 8.26–8.27. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_CONV :
    (∀ {f g : ℝ → ℂ}, Integrable f volume → Integrable g volume → Integrable (conv1D f g) volume) ∧
    (∀ {f g : ℝ → ℂ}, Integrable f volume → Integrable g volume → ∀ ξ : ℝ,
      fourier1D (conv1D f g) ξ = fourier1D f ξ * fourier1D g ξ) ∧
    (∀ {f : ℝ → ℂ}, Integrable f volume → ∀ (t : ℝ), 0 < t → ∀ x : ℝ,
      ∫ ξ, fourier1D f ξ * (gaussH t ξ : ℂ) *
          Complex.exp (((2 : ℝ) * π : ℂ) * Complex.I * ((x * ξ : ℝ) : ℂ)) ∂volume
        = conv1D f (fun y => (gaussK t y : ℂ)) x) :=
  ⟨conv1D_integrable, fourier1D_conv, conv1D_gauss⟩
