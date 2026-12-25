import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Plancherel
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Slices

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-PL2D** · Plancherel theorem on the plane for `C_c^∞`
functions (Pardon B.5.2, p. 146; Folland, Real Analysis, Thm 8.29 in dimension two). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_PL2D {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) :
    Integrable (fun ξ => ‖planeFourier v ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖planeFourier v ξ‖ ^ 2 ∂volume = ∫ x, v x ^ 2 ∂volume :=
  planeFourier_plancherel hv hs
