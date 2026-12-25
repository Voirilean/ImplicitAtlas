import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Defs

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR-BASIC** · Elementary API of the one-dimensional and plane
Fourier transforms: linearity, reflection, conjugation, and the `L¹` bounds of Folland, Real Analysis,
Thm 8.22 (`f̂` bounded and continuous for `f ∈ L¹`). -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_FOUR_BASIC :
    (∀ (f g : ℝ → ℂ) (ξ : ℝ), Integrable f volume → Integrable g volume →
      fourier1D (f + g) ξ = fourier1D f ξ + fourier1D g ξ) ∧
    (∀ (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ), fourier1D (fun x => c * f x) ξ = c * fourier1D f ξ) ∧
    (∀ (f : ℝ → ℂ) (ξ : ℝ), fourier1D (fun x => f (-x)) ξ = fourier1D f (-ξ)) ∧
    (∀ (f : ℝ → ℂ) (ξ : ℝ),
      fourier1D (fun x => starRingEnd ℂ (f x)) ξ = starRingEnd ℂ (fourier1D f (-ξ))) ∧
    (∀ (f : ℝ → ℂ), Integrable f volume → Continuous (fourier1D f)) ∧
    (∀ (f : ℝ → ℂ), Integrable f volume → ∀ ξ : ℝ, ‖fourier1D f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume) ∧
    (∀ (v w : PlaneCoord → ℝ) (ξ : PlaneCoord),
      Integrable v volume → Integrable w volume →
      planeFourier (v + w) ξ = planeFourier v ξ + planeFourier w ξ) ∧
    (∀ (c : ℝ) (v : PlaneCoord → ℝ) (ξ : PlaneCoord),
      planeFourier (fun x => c * v x) ξ = (c : ℂ) * planeFourier v ξ) ∧
    (∀ (v : PlaneCoord → ℝ), Continuous v → HasCompactSupport v →
      Integrable (fun x => (v x : ℂ)) volume) :=
  ⟨fourier1D_add, fourier1D_const_mul, fourier1D_comp_neg, fourier1D_conj, fun f hf => continuous_fourier1D hf,
    fun f hf ξ => norm_fourier1D_le hf ξ, planeFourier_add, planeFourier_const_mul,
    fun v hv hs => integrable_coe_of_compact_support hv hs⟩
