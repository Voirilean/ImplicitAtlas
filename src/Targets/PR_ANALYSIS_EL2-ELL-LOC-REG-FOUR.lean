import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Basic

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR** · Pardon B.5.2 (p. 146): Plancherel on the plane. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) :
    (Integrable (fun ξ => ‖planeFourier v ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖planeFourier v ξ‖ ^ 2 ∂volume = ∫ x, v x ^ 2 ∂volume) ∧
      ∀ (d : Fin 2) (ξ : PlaneCoord),
        planeFourier (fun x => fderiv ℝ v x (planeDir d)) ξ =
          ((2 * π : ℝ) : ℂ) * Complex.I * ((ξ d : ℝ) : ℂ) * planeFourier v ξ :=
  ⟨planeFourier_plancherel hv hs, planeFourier_fderiv hv hs⟩
