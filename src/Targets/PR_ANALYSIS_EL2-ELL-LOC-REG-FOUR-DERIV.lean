import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Deriv

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-DERIV** · Derivative rule for the plane Fourier transform
(Folland, Real Analysis, Thm 8.22 (e); Pardon B.5.2, p. 146). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_DERIV {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) (d : Fin 2) (ξ : PlaneCoord) :
    planeFourier (fun x => fderiv ℝ v x (planeDir d)) ξ =
      ((2 * π : ℝ) : ℂ) * Complex.I * ((ξ d : ℝ) : ℂ) * planeFourier v ξ :=
  planeFourier_fderiv hv hs d ξ
