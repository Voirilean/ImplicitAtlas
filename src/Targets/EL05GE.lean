import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff
example : Prop := @FloerThickeningAnalysis
#check @IsThickenedFloerPair
end ImplicitAtlas.Full.EL
end
