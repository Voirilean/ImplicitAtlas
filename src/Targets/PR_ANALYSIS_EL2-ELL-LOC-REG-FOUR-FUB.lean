import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Fubini

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-FUB** · Fubini–Tonelli on the plane in the coordinates
`planePt` (Folland, Real Analysis, Thm 2.37 / 2.39) and the plane Fourier transform as an iterated
one-dimensional transform (Folland, Real Analysis, Thm 8.22 applied twice). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_FUB :
    (∀ {F : PlaneCoord → ℝ}, Measurable F →
      ∫⁻ x, ENNReal.ofReal (F x) ∂volume = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (F (planePt a b)) ∂volume ∂volume) ∧
    (∀ {F : PlaneCoord → ℝ}, Integrable F volume →
      ∫ x, F x ∂volume = ∫ a, ∫ b, F (planePt a b) ∂volume ∂volume) ∧
    (∀ {v : PlaneCoord → ℝ}, Integrable (fun x => (v x : ℂ)) volume → ∀ ξ : PlaneCoord,
      planeFourier v ξ =
        fourier1D (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) (ξ 0)) (ξ 1)) :=
  ⟨plane_lintegral_iterated, plane_integral_iterated, planeFourier_iterated⟩
