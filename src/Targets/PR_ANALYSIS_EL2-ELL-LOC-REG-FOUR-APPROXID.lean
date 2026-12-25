import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.ApproxIdentity

open MeasureTheory
open Real
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-APPROXID** · The heat kernels form an approximate identity
(Folland, Real Analysis, Thm 8.15 (b)): `f * G_t → f` at every continuity point of `f ∈ L¹`. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_APPROXID {f : ℝ → ℂ} (hf : Integrable f volume)
    {x : ℝ} (hx : ContinuousAt f x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
      ‖conv1D f (fun y => (gaussK t y : ℂ)) x - f x‖ < ε :=
  gaussK_approx_identity hf hx ε hε
