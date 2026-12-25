import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Basic
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_ASSEMBLE :
    (∀ (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (s : Fin m → ℕ) (g : Fin m → PlaneCoord → ℝ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ))
    (hG : ∀ i : Fin m, HasChartWeakJet U (s i) p (g i) (G i)) (α : ℕ × ℕ)
    (hα : ∀ i : Fin m, α.1 + α.2 ≤ s i)
    (q : Fin m → ℝ≥0∞) (hq : ∀ i : Fin m, p ≤ q i ∧ q i < ∞)
    (hs : ∑ i, 1 / (q i).toReal = 1 / p.toReal)
    (hmem : ∀ (i : Fin m) (β : ℕ × ℕ), β.1 ≤ α.1 → β.2 ≤ α.2 →
      Memℒp (G i β) (q i) (volume.restrict V)),
    chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) ∧
    ∀ M : Fin m → ℝ≥0∞,
      (∀ (i : Fin m) (β : ℕ × ℕ), β.1 ≤ α.1 → β.2 ≤ α.2 →
        eLpNorm (G i β) (q i) (volume.restrict V) ≤ M i) →
      eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i) ∧
    (∀ (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (s : Fin m → ℕ) (g : Fin m → PlaneCoord → ℝ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ))
    (hG : ∀ i : Fin m, HasChartWeakJet U (s i) p (g i) (G i)) (α : ℕ × ℕ)
    (hα : ∀ i : Fin m, α.1 + α.2 ≤ s i)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) (hq : AllocatedHolder V m p G α q),
    chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) ∧
    ∀ M : Fin m → ℝ≥0∞,
      (∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
        ∀ i : Fin m, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) ≤ M i) →
      eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i) :=
  ⟨chartWeakLeibnizMulti, chartWeakLeibnizMultiAllocated⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
