import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult.Basic
noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult
theorem verify_XT3_FA_SECEXP_MULT :
    ∀ (Surf : Type) [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
      (A κ ρ : Type) [Fintype A] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
      (S : ChartSystem Surf A) (R : BundleCocycle S ρ), SmoothNormalizedAtlas S R →
    ∀ (j : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition j 0 p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SectionFamily A κ) (t : SectionFamily A ρ),
      M ∈ sobolevSections S (ExpSections.coordBundle S κ) j p →
      t ∈ sobolevSections S R j p →
      ∀ (a : A) (c : κ) (d : ρ),
        IsChartSobolev (S.core a) j p (fun y => M a y c * t a y d) ∧
        chartSobolevNorm (S.core a) j p (fun y => M a y c * t a y d) ≤
          C * sobolevNorm S j p M * sobolevNorm S j p t :=
  mult_bound
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult
