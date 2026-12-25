import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Weak
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Norm

/-!
# The multi-factor weak Leibniz rule (B.1.6)

The two statements assemble the weak derivative identity (`allocatedWeakDerivative`) and the
`Lᵖ` bound of the Leibniz jet (`allocatedJetNorm`). The version with one Hölder exponent per
factor is the case `q ω i = q i` of the version whose exponents depend on the allocation.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

theorem chartWeakLeibnizMultiAllocated :
    ∀ (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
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
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i := by
  intro U V hU hV hVU m hm p hp s g G hG α hα q hq
  exact ⟨allocatedWeakDerivative U V hU hV hVU m hm p hp s g G hG α hα q hq,
    (allocatedJetNorm V m p hp G α q hq).2⟩

theorem chartWeakLeibnizMulti :
    ∀ (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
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
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i := by
  intro U V hU hV hVU m hm p hp s g G hG α hα q hq hs hmem
  have below : ∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
      ∀ i : Fin m, (ω i).1 ≤ α.1 ∧ (ω i).2 ≤ α.2 := by
    intro ω h1 h2 i
    exact ⟨(Finset.single_le_sum (f := fun j => (ω j).1) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans h1,
      (Finset.single_le_sum (f := fun j => (ω j).2) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans h2⟩
  have hQ : AllocatedHolder V m p G α (fun _ i => q i) := fun ω h1 h2 =>
    ⟨fun i => (hq i).1, hs, fun i => hmem i (ω i) (below ω h1 h2 i).1 (below ω h1 h2 i).2⟩
  obtain ⟨hweak, hnorm⟩ := chartWeakLeibnizMultiAllocated U V hU hV hVU m hm p hp s g G hG α hα
    (fun _ i => q i) hQ
  exact ⟨hweak, fun M hM => hnorm M fun ω h1 h2 i =>
    hM i (ω i) (below ω h1 h2 i).1 (below ω h1 h2 i).2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
