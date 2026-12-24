import Mathlib
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Closed

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_GAP_CLOSED {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) :
    (∀ (u : ℕ → ↥(orbitH1 V)) (y z : OrbitL2 V),
      Filter.Tendsto (fun n => (u n).val) Filter.atTop (𝓝 y) →
      Filter.Tendsto (fun n => A (u n)) Filter.atTop (𝓝 z) →
      ∃ v : ↥(orbitH1 V), v.val = y ∧ A v = z) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ u : ↥(orbitH1 V), c * ‖u.val‖ ≤ ‖A u‖ :=
  closedAndCoercive A hs hi hcompact
