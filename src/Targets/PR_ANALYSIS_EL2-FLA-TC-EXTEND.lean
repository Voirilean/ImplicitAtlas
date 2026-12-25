import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Extend
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_EXTEND (n m : ℕ) (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W) :
    ∃ (Φ' : ℝ × (Fin n → ℝ) → Fin m → ℝ) (L : NNReal),
      ContDiff ℝ ∞ Φ' ∧ HasCompactSupport Φ' ∧ LipschitzWith L Φ' ∧ ∀ z ∈ K, Φ' z = Φ z :=
  smoothCompactExtension n m W K hW hK hKW Φ hΦ

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
