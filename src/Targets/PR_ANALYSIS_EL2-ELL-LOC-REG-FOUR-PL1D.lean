import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Plancherel

open MeasureTheory
open Real
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-PL1D** · Plancherel theorem on `ℝ` for `C_c^∞` functions
(Folland, Real Analysis, Thm 8.29; Stein–Shakarchi, Fourier Analysis, Thm 5.8;
Grafakos, Classical Fourier Analysis, Thm 2.2.14). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_PL1D {f : ℝ → ℂ} (hv : ∀ m : ℕ, ContDiff ℝ m f)
    (hs : HasCompactSupport f) :
    Integrable (fun ξ => ‖fourier1D f ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖fourier1D f ξ‖ ^ 2 ∂volume = ∫ x, ‖f x‖ ^ 2 ∂volume :=
  fourier1D_plancherel hv hs
