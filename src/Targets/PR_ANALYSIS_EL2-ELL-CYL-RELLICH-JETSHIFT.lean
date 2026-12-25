import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `jet_shift` of the sub-card. -/
theorem verify_jet_shift :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U (n + 1) p f G) (d : Fin 2), HasChartWeakJet U n p (G (unitMultiIndex d)) (fun ab => G (ab + unitMultiIndex d)) ∧
      chartSobolevNorm U n p (G (unitMultiIndex d)) ≤ chartSobolevNorm U (n + 1) p f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.jet_shift

/-- Formal target `jet_shift_iter` of the sub-card. -/
theorem verify_jet_shift_iter :
    ∀ {U : Set PlaneCoord} (hU : IsOpen U) {N : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U N p f G) (e : ℕ × ℕ) (he : e.1 + e.2 ≤ N), HasChartWeakJet U (N - (e.1 + e.2)) p (G e) (fun ab => G (ab + e)) ∧
      chartSobolevNorm U (N - (e.1 + e.2)) p (G e) ≤ chartSobolevNorm U N p f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.jet_shift_iter

end