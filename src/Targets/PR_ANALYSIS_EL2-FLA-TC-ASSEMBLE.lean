import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_ASSEMBLE (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ, ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C ∧
      ((∀ y ∈ U, Φ (y 0, 0) = 0) →
        (∀ y ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K) →
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤
          C * ∑ i, chartSobolevENorm U k 2 (fun y => f y i)) :=
  sobolevComposition n m k hk U V hU hV hVU W K hW hK hKW Φ hΦ R hR

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
