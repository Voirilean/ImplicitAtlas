import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Translate

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

/-- Formal target `eLpNorm_translate_smooth_le` of the sub-card. -/
theorem verify_eLpNorm_translate_smooth_le :
    ∀ {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {h : PlaneCoord → ℝ} (hC : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (a : PlaneCoord), eLpNorm (fun x => h (x - a) - h x) p volume ≤
      ENNReal.ofReal ‖a‖ * (eLpNorm (fun x => fderiv ℝ h x (planeDir 0)) p volume +
        eLpNorm (fun x => fderiv ℝ h x (planeDir 1)) p volume) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.eLpNorm_translate_smooth_le

end