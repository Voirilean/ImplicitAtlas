import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Supercritical.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PR_ANALYSIS_EL2_SE_MUL_EMBP :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
      ∀ (s j : ℕ) (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
        2 < ((s : ℝ) - (j : ℝ)) * p.toReal →
        ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
          HasChartWeakJet U s p f G → ∀ ab ∈ chartMultiIndices j,
          eLpNorm (G ab) q (volume.restrict V) ≤ ENNReal.ofReal (C * chartSobolevNorm U s p f) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Supercritical.chartSobolevEmbedLqSupercritical
