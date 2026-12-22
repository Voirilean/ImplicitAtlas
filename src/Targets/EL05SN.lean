import ImplicitAtlas.Specs.Full.EL.SectionPointValues

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
example : Prop := SectionPointAnalysis
variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

example (h : SectionPointAnalysis) : ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ENNReal), IsSobolevExponent p → 
    ChartSobolevPointwiseCondition k 0 p →
    ∀ s ∈ sobolevSections S T k p, ∀ a z, z ∈ (S.chart a).source →
      ∃! v, IsPointValue S s a z v :=
  sectionPointAnalysis_spec h

end ImplicitAtlas.Full.EL
end
