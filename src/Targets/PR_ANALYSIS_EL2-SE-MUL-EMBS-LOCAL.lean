import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Local

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
theorem verify_local :
∀ (W V : Set PlaneCoord), IsOpen W → IsOpen V → IsChartRelCompact V W →
  ∀ (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
    p.toReal < 2 → 1 / q.toReal ≥ 1 / p.toReal - 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ℝ, ContDiff ℝ 1 u →
      eLpNorm u q (volume.restrict V) ≤ ENNReal.ofReal C *
        (eLpNorm u p (volume.restrict W) +
         eLpNorm (fun x => fderiv ℝ u x (planeDir 0)) p (volume.restrict W) +
         eLpNorm (fun x => fderiv ℝ u x (planeDir 1)) p (volume.restrict W)) := smoothLocalSubcritical
