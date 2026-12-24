import Mathlib
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Basic

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_GAP_ASSEMBLE {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) : ∃ gap : ℝ, isEndGap (orbitH1 V) A gap ∧
      ∀ u : ↥(orbitH1 V), gap * ‖u.val‖ ≤ ‖A u‖ :=
  gapOfCompactGraph A hs hi hcompact
