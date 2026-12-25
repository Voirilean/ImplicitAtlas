import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Cutoff

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `chartSobolevNorm_cutoff_le_core` of the sub-card. -/
theorem verify_chartSobolevNorm_cutoff_le_core :
    ∀ (U : Set PlaneCoord) (hU : IsOpen U) (χ : PlaneCoord → ℝ)
    (hχ : ∀ m : ℕ, ContDiff ℝ m χ) (hs : HasCompactSupport χ) (hsub : tsupport χ ⊆ U)
    {k k' : ℕ} (hk' : k' ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p),
    ∃ C : ℝ, ∀ f : PlaneCoord → ℝ, IsChartSobolev U k p f →
      IsChartSobolev U k' p (fun x => χ x * f x) ∧
        chartSobolevNorm U k' p (fun x => χ x * f x) ≤ C * chartSobolevNorm U k p f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.chartSobolevNorm_cutoff_le_core

end