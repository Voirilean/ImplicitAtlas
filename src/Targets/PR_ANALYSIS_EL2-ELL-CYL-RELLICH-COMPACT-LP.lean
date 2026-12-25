import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `lp_compact_cutoff` of the sub-card. -/
theorem verify_lp_compact_cutoff :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) (ψ : PlaneCoord → ℝ)
    (hψ : IsChartTestFunction U ψ) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (w : ℕ → PlaneCoord → ℝ) (hw : ∀ n, IsChartSobolev U 1 p (w n))
    (hb : ∃ B : ℝ, ∀ n, chartSobolevNorm U 1 p (fun x => ψ x * w n x) ≤ B), ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun x => ψ x * (w (v i) x - w (v j) x)) p (volume.restrict U)
        < ENNReal.ofReal δ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.lp_compact_cutoff

end