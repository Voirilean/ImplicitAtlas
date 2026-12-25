import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

/-!
# Weak multi-factor Leibniz rule with Hölder exponents allocated per derivative (maintenance
`FIX_EL2_SE_LBZ_ALLOCATION`)

The first conjunct is the original interface `chartWeakLeibnizMulti`: one finite Hölder
exponent vector `q : Fin m → ℝ≥0∞` (`p ≤ q i`, `q i < ∞`, `∑ i, 1 / (q i).toReal = 1 / p.toReal`)
shared by every lower allocation `β ≤ α`.  It is kept verbatim and is not withdrawn.

The second conjunct is the enhanced interface `chartWeakLeibnizMultiAllocated`: the Hölder
exponents `q ω i` may depend on the actual derivative allocation
`ω : Fin m → ℕ × ℕ` (`∑ i, (ω i).1 ≤ α.1`, `∑ i, (ω i).2 ≤ α.2`), and `q ω i = ∞` is allowed
(`1 / (⊤ : ℝ≥0∞).toReal = 0`).  The first conjunct is the constant-`q` special case of the second.
Weak Leibniz rule for Sobolev functions, Adams–Fournier Thm 4.39 (mollification + Hölder);
used implicitly in Pardon (B.1.6), §B.4 and Remark C.4.2.
-/

theorem verify_PR_ANALYSIS_EL2_SE_MUL_LBZ :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
      ∀ (m : ℕ), 0 < m → ∀ (p : ℝ≥0∞), IsSobolevExponent p →
      ∀ (s : Fin m → ℕ) (g : Fin m → PlaneCoord → ℝ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)),
        (∀ i : Fin m, HasChartWeakJet U (s i) p (g i) (G i)) → ∀ α : ℕ × ℕ, (∀ i : Fin m, α.1 + α.2 ≤ s i) →
        (∀ q : Fin m → ℝ≥0∞, (∀ i : Fin m, p ≤ q i ∧ q i < ∞) → (∑ i, 1 / (q i).toReal = 1 / p.toReal) →
        (∀ (i : Fin m) (β : ℕ × ℕ), β.1 ≤ α.1 → β.2 ≤ α.2 → Memℒp (G i β) (q i) (volume.restrict V)) →
        chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) ∧
        ∀ M : Fin m → ℝ≥0∞,
          (∀ (i : Fin m) (β : ℕ × ℕ), β.1 ≤ α.1 → β.2 ≤ α.2 →
            eLpNorm (G i β) (q i) (volume.restrict V) ≤ M i) →
          eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
            ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i) ∧
        (∀ q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞,
          (∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
            (∀ i : Fin m, p ≤ q ω i) ∧ (∑ i, 1 / (q ω i).toReal = 1 / p.toReal) ∧
            (∀ i : Fin m, Memℒp (G i (ω i)) (q ω i) (volume.restrict V))) →
          chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) ∧
          ∀ M : Fin m → ℝ≥0∞,
            (∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
              ∀ i : Fin m, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) ≤ M i) →
            eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
              ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i) :=
  fun U V hU hV hVU m hm p hp s g G hG α hα =>
    ⟨chartWeakLeibnizMulti U V hU hV hVU m hm p hp s g G hG α hα,
      chartWeakLeibnizMultiAllocated U V hU hV hVU m hm p hp s g G hG α hα⟩
