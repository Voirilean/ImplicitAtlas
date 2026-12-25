import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.MollifyError

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `mollify_error_le` of the sub-card. -/
theorem verify_mollify_error_le :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) {p : ℝ≥0∞} (hp : IsSobolevExponent p), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (h : PlaneCoord → ℝ),
      IsChartSobolev U 1 p h → (∀ x ∉ K, h x = 0) → ∀ ε ∈ Set.Ioo 0 ε₀,
        eLpNorm (fun x => mollify U ε h x - h x) p (volume.restrict U) ≤
          ENNReal.ofReal (C * ε) * ENNReal.ofReal (chartSobolevNorm U 1 p h) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.mollify_error_le

/-- Formal target `mollify_lipschitz` of the sub-card. -/
theorem verify_mollify_lipschitz :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) {p : ℝ≥0∞} (hp : IsSobolevExponent p), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∃ L : ℝ, 0 < L ∧
      ∀ (h : PlaneCoord → ℝ), IsChartSobolev U 1 p h → (∀ x ∉ K, h x = 0) →
        (∀ x, |mollify U ε h x| ≤ L * chartSobolevNorm U 1 p h) ∧
        (∀ x y, |mollify U ε h x - mollify U ε h y| ≤
          L * chartSobolevNorm U 1 p h * ‖x - y‖) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.mollify_lipschitz

end