import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Output

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_PR_ANALYSIS_EL2_FLA_TC_SMOOTH_OUTPUT :
  ∀ (n m k : ℕ) (V : Set PlaneCoord) (hV : IsOpen V)
      (hVfin : volume V ≠ ⊤) (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤),
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (g : PlaneCoord → ℝ × (Fin n → ℝ)) (u : PlaneCoord → Fin m → ℝ),
          ContDiff ℝ ∞ g → ContDiff ℝ ∞ u →
          (∀ r : ℕ, r ≤ k →
            (∫⁻ x in V, (‖iteratedFDeriv ℝ r g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤ B) →
          (∀ x ∈ V, ∀ r : ℕ, r ≤ k →
            (‖iteratedFDeriv ℝ r u x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
              A * (1 + ∑ s ∈ Finset.range (k + 1),
                (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ))) →
          (∀ j, IsChartSobolev V k 2 (fun y => u y j)) ∧
          (∑ j, chartSobolevENorm V k 2 (fun y => u y j)) ≤ C := smoothOutputBounds
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
