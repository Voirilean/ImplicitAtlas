import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Hadamard
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_HADAMARD (n m : ℕ) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ Ψ : ℝ × ((Fin n → ℝ) × ℝ) → Fin m → ℝ,
      ContDiff ℝ ∞ Ψ ∧ ∀ (t : ℝ) (v : Fin n → ℝ) (a : ℝ),
        Φ (t,a • v) - Φ (t,0) = a • Ψ (t,v,a) :=
  compositionHadamard n m Φ hΦ

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
