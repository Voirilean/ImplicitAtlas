import ImplicitAtlas.Specs.Full.EL.FloerDerivative

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff
example : FloerOperatorDatum → ∀ {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y], (W →L[ℝ] Y) → Prop := @RealizesFloerDerivative
example : Prop := @FloerDerivativeAnalysis
end ImplicitAtlas.Full.EL
end
