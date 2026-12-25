import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem.Basic
noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem
theorem verify_XT3_FA_SECEXP_NEM :
    ∀ (Surf : Type) [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
      (A κ μ : Type) [Fintype A] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (S : ChartSystem Surf A), SmoothNormalizedAtlas S (ExpSections.coordBundle S κ) →
    ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    ∀ [NormedAddCommGroup (ExpSections.MapSpace S κ k p)]
      [NormedSpace ℝ (ExpSections.MapSpace S κ k p)]
      [NormedAddCommGroup (ExpSections.MapSpace S μ k p)]
      [NormedSpace ℝ (ExpSections.MapSpace S μ k p)],
      RealizesSectionNorm S (ExpSections.coordBundle S κ) k p →
      RealizesSectionNorm S (ExpSections.coordBundle S μ) k p →
      (∀ x : ExpSections.MapSpace S κ k p, ∃ s, ExpSections.ContinuousRep x s) ∧
      ∀ (Ω : Set (κ → ℝ)), IsOpen Ω → ∀ (Φ : (κ → ℝ) → (μ → ℝ)),
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) →
        ∃ 𝒰 : Set (ExpSections.MapSpace S κ k p),
          (∀ x, x ∈ 𝒰 ↔ ∀ s, ExpSections.ContinuousRep x s →
            ∀ a y, y ∈ (S.chart a).target → s a y ∈ Ω) ∧
          IsOpen 𝒰 ∧
          ∃ N : ExpSections.MapSpace S κ k p → ExpSections.MapSpace S μ k p,
            (∀ x ∈ 𝒰, ∀ s, ExpSections.ContinuousRep x s →
              ExpSections.ContinuousRep (N x) (fun a y => Φ (s a y))) ∧
            ∀ r : ℕ, ContDiffOn ℝ r N 𝒰 :=
  nemytskii
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Nem
