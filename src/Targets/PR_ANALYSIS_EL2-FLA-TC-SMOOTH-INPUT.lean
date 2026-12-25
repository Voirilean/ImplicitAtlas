import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Input

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_PR_ANALYSIS_EL2_FLA_TC_SMOOTH_INPUT :
  ∀ (n k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord)
      (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
      (R : ℝ≥0∞) (hR : R ≠ ⊤),
      ∃ L : ℝ, 0 ≤ L ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
        ∀ f : PlaneCoord → Fin n → ℝ, ContDiff ℝ ∞ f →
          (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
          let g : PlaneCoord → ℝ × (Fin n → ℝ) := fun y => (y 0, f y)
          ContDiff ℝ ∞ g ∧
          (∀ x ∈ V, ∀ r : ℕ, r ≤ k - 2 → ‖iteratedFDeriv ℝ r g x‖ ≤ L) ∧
          (∀ r : ℕ, r ≤ k →
            (∫⁻ x in V, (‖iteratedFDeriv ℝ r g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ B) := smoothInputBounds
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
