import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.Rellich

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_CMP_RELLICH {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (u w : ℕ → OrbitL2 V) (hw : ∀ n, IsOrbitDerivative (u n) (w n))
    (huBound : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) (hwBound : ∃ B : ℝ, ∀ n, ‖w n‖ ≤ B) : ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
    Filter.Tendsto (fun n => u (φ n)) Filter.atTop (𝓝 y) :=
  periodicRellich u w hw huBound hwBound
