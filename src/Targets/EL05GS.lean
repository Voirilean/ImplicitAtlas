import ImplicitAtlas.Specs.Full.EL.FloerSectionModels

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff
example : FloerOperatorDatum → ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W], Type 1 := @FloerSourceModel
example : FloerOperatorDatum → ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y], Type 1 := @FloerTargetModel
example : Prop := @FloerSectionAnalysis
end ImplicitAtlas.Full.EL
end
