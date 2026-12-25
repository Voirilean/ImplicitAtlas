import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Limit

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
theorem verify_limit :
∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
  ∀ (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
    p.toReal < 2 → 1 / q.toReal ≥ 1 / p.toReal - 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : PlaneCoord → ℝ)
      (G : ℕ × ℕ → PlaneCoord → ℝ), HasChartWeakJet U s p f G →
      ∀ a b : ℕ, a+b+1 ≤ s →
      eLpNorm (G (a,b)) q (volume.restrict V) ≤ ENNReal.ofReal C *
        (eLpNorm (G (a,b)) p (volume.restrict U) +
         eLpNorm (G (a+1,b)) p (volume.restrict U) +
         eLpNorm (G (a,b+1)) p (volume.restrict U)) := weakJetStepSubcritical
