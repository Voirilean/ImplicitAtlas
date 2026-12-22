import ImplicitAtlas.Specs.Full.EL.FloerLinearization

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example : Prop := FloerLinearizationAnalysis
example (x : FloerOperatorDatum) (D : W →L[ℝ] Y) : Prop := IsFloerLinearization x D

end ImplicitAtlas.Full.EL
end
