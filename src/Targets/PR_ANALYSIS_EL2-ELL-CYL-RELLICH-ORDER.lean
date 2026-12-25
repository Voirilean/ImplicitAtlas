import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `isChartSobolev_mono_order` of the sub-card. -/
theorem verify_isChartSobolev_mono_order :
    ∀ {U : Set PlaneCoord} {m k : ℕ} {p : ℝ≥0∞} (hmk : m ≤ k)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f), IsChartSobolev U m p f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.isChartSobolev_mono_order

/-- Formal target `chartSobolevNorm_mono_order` of the sub-card. -/
theorem verify_chartSobolevNorm_mono_order :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) {m k : ℕ} (hmk : m ≤ k)
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f), IsChartSobolev U m p f ∧ chartSobolevNorm U m p f ≤ chartSobolevNorm U k p f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.chartSobolevNorm_mono_order

end