import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.Modulus

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_CMP_MODULUS {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (u w : OrbitL2 V) (hw : IsOrbitDerivative u w) : ∃ f : ℝ → V, Continuous f ∧ (u : ℝ → V) =ᵐ[orbitMeasure] f ∧ f 0 = f 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ ‖u‖ + 2 * ‖w‖) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f s - f t‖ ≤ Real.sqrt |s - t| * ‖w‖ :=
  orbitRepresentativeEstimates u w hw
