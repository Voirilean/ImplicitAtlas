import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
example : Prop := SectionAtlasAnalysis
variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

example (h : SectionAtlasAnalysis) : ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ENNReal), IsSobolevExponent p → 
    ∀ s ∈ sobolevSections S T k p, ∀ a i,
      IsChartSobolevLoc (S.chart a).target k p (fun y => s a y i) :=
  sectionAtlasAnalysis_spec h

end ImplicitAtlas.Full.EL
end
