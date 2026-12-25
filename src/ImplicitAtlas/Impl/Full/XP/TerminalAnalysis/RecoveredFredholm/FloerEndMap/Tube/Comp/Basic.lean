import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Zero

/-! Pardon, arXiv:1309.2370, C.4: one finite constant for both composition bounds on tubes.

`compositionGeneralBound` and `compositionZeroBound` are proved for exactly the same data
(smooth `Φ`, compact `K ⊆ W`, open `U`, relatively compact core `V`, finite `R`), so their
two constants can be merged into a single one: their maximum. The maximum of two finite
constants is finite, dominates both bounds, and leaves the Sobolev membership untouched. -/

noncomputable section

open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

theorem sobolevComposition (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ,
      ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C ∧
      ((∀ y ∈ U, Φ (y 0, 0) = 0) →
        (∀ y ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K) →
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤
          C * ∑ i, chartSobolevENorm U k 2 (fun y => f y i)) := by
  obtain ⟨Cg, hg_top, hg⟩ :=
    compositionGeneralBound n m k hk U V hU hV hVU W K hW hK hKW Φ hΦ R hR
  obtain ⟨Cz, hz_top, hz⟩ :=
    compositionZeroBound n m k hk U V hU hV hVU W K hW hK hKW Φ hΦ R hR
  have hlt : max Cg Cz < ⊤ :=
    max_lt_iff.2 ⟨lt_iff_le_and_ne.2 ⟨le_top, hg_top⟩, lt_iff_le_and_ne.2 ⟨le_top, hz_top⟩⟩
  refine ⟨max Cg Cz, hlt.ne, fun f hf hKf hnorm => ⟨?_, ?_, fun h0 hseg => ?_⟩⟩
  · exact (hg f hf hKf hnorm).1
  · exact le_trans (hg f hf hKf hnorm).2 (le_max_left _ _)
  · exact le_trans (hz f hf hKf hnorm h0 hseg) (mul_le_mul_right' (le_max_right _ _) _)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
