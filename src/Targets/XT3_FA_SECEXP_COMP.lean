import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp.Basic
noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp
theorem verify_XT3_FA_SECEXP_COMP :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
    ∀ (κ : Type) [Fintype κ] (Ω : Set (PlaneCoord × (κ → ℝ))), IsOpen Ω →
    ∀ (Φ : PlaneCoord × (κ → ℝ) → ℝ), (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) →
    ∀ (Q : Set (PlaneCoord × (κ → ℝ))), IsCompact Q → Q ⊆ Ω →
    ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    ∀ M : ℝ, ∃ C : ℝ, ∀ z : PlaneCoord → κ → ℝ,
      ContinuousOn z U → (∀ y ∈ U, (y, z y) ∈ Q) →
      (∀ c, IsChartSobolev U k p (fun y => z y c)) →
      (∀ c, chartSobolevNorm U k p (fun y => z y c) ≤ M) →
      IsChartSobolev V k p (fun y => Φ (y, z y)) ∧
        chartSobolevNorm V k p (fun y => Φ (y, z y)) ≤ C :=
  comp_bound
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp
