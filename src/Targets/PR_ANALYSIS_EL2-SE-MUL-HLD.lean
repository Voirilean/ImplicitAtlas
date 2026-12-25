import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PR_ANALYSIS_EL2_SE_MUL_HLD :
    (∀ (m : ℕ) (V : Set PlaneCoord) (p : ℝ≥0∞), 1 ≤ p →
      ∀ q : Fin m → ℝ≥0∞, (∀ i : Fin m, 1 ≤ q i) → (∑ i, 1 / (q i).toReal = 1 / p.toReal) →
      ∀ h : Fin m → PlaneCoord → ℝ, (∀ i : Fin m, Memℒp (h i) (q i) (volume.restrict V)) →
      eLpNorm (fun y => ∏ i, h i y) p (volume.restrict V) ≤ ∏ i, eLpNorm (h i) (q i) (volume.restrict V)) ∧
    (∀ (m : ℕ), 0 < m → ∀ p : ℝ≥0∞, IsSobolevExponent p → ∀ k : ℕ, 2 < (k : ℝ) * p.toReal →
      ∀ d : Fin m → ℕ, ∑ i, d i ≤ k → ∀ α : Fin m → ℕ × ℕ,
      ∑ i, ((α i).1 + (α i).2 : ℕ) ≤ k - ∑ i, d i →
      ∃ q : Fin m → ℝ≥0∞, (∀ i : Fin m, p ≤ q i ∧ (q i = ∞ →
        2 < ((k : ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ)) * p.toReal)) ∧ (∑ i, 1 / (q i).toReal = 1 / p.toReal) ∧
        (∀ i : Fin m, 1 / (q i).toReal ≥ 1 / p.toReal - ((k : ℝ) - (d i : ℝ) - (((α i).1 + (α i).2 : ℕ) : ℝ)) / 2)) :=
  ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.eLpNorm_prod_le,
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Hoelder.hoelderExponents⟩
