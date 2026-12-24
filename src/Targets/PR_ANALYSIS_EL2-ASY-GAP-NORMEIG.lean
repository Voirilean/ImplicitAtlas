import Mathlib
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.NormEigen

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_GAP_NORMEIG {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hSym : ∀ y z : H, ⟪T y, z⟫ = ⟪y, T z⟫) (hT : T ≠ 0)
    (hCompact : ∀ f : ℕ → H, (∀ n, ‖f n‖ ≤ 1) →
      ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => T (f (φ n))) Filter.atTop (𝓝 y)) : ∃ (μ : ℝ) (v : H), v ≠ 0 ∧ T v = μ • v ∧ |μ| = ‖T‖ :=
  compactSymmetricNormEigen T hSym hT hCompact
