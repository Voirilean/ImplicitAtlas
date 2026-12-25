import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth.Chain

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
theorem verify_PR_ANALYSIS_EL2_FLA_TC_SMOOTH_CHAIN :
  ∀ (n m k : ℕ) (hk : 4 ≤ k) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ)
      (hΦ : ContDiff ℝ ∞ Φ) (hcs : HasCompactSupport Φ) (L : ℝ) (hL : 0 ≤ L),
      ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
        ∀ (g : PlaneCoord → ℝ × (Fin n → ℝ)), ContDiff ℝ ∞ g →
          ∀ x : PlaneCoord, (∀ r : ℕ, r ≤ k - 2 → ‖iteratedFDeriv ℝ r g x‖ ≤ L) →
          ∀ r : ℕ, r ≤ k →
            (‖iteratedFDeriv ℝ r (Φ ∘ g) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
              A * (1 + ∑ s ∈ Finset.range (k + 1),
                (‖iteratedFDeriv ℝ s g x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) := smoothChainPointwise
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
