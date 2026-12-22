import ImplicitAtlas.Specs.Full.EL.SectionBanach

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
example : Prop := SectionBanachAnalysis
variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

example (h : SectionBanachAnalysis) : ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ENNReal), IsSobolevExponent p → 
    SectionBanachExists S T k p :=
  sectionBanachAnalysis_spec h

end ImplicitAtlas.Full.EL
end
