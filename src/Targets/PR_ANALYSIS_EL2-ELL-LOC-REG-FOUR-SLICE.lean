import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Slices

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-SLICE** · Slices of the partial (one-dimensional) Fourier
transform of a smooth compactly supported function on the plane: smoothness in the transverse
variable, compact support, and joint measurability. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_SLICE :
    (∀ {v : PlaneCoord → ℝ}, (∀ m : ℕ, ContDiff ℝ m v) → HasCompactSupport v → ∀ (m : ℕ) (c : ℝ),
      ContDiff ℝ m (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c)) ∧
    (∀ {v : PlaneCoord → ℝ}, HasCompactSupport v → ∀ c : ℝ,
      HasCompactSupport (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c)) ∧
    (∀ {v : PlaneCoord → ℝ}, Continuous v → HasCompactSupport v →
      Measurable (fun p : ℝ × ℝ => fourier1D (fun a => (v (planePt a p.2) : ℂ)) p.1)) :=
  ⟨slice_contDiff, slice_compact_support, slice_measurable⟩
