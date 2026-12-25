import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic

open ImplicitAtlas.Full.EL MeasureTheory
open scoped ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_COMP :
    ∀ (n m k : ℕ), 4 ≤ k →
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
    ∀ (W K : Set (ℝ × (Fin n → ℝ))), IsOpen W → IsCompact K → K ⊆ W →
    ∀ Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ, ContDiffOn ℝ ∞ Φ W →
    ∀ R : ℝ≥0∞, R ≠ ⊤ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ f : PlaneCoord → Fin n → ℝ, ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
        (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C ∧
        ((∀ y ∈ U, Φ (y 0, 0) = 0) →
          (∀ y ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K) →
          (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤
            C * ∑ i, chartSobolevENorm U k 2 (fun y => f y i)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.sobolevComposition
