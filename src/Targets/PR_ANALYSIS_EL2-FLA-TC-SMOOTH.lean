import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth
noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_FLA_TC_SMOOTH (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) (R : ℝ≥0∞) (hR : R ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ, ContDiff ℝ ∞ f →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C :=
  smoothCompositionBound n m k hk U V hU hV hVU Φ hΦ hcs R hR

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
