import ImplicitAtlas.Specs.Full.EL.SobolevLegality

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
example : Prop := SobolevLegalityAnalysis
example (h : SobolevLegalityAnalysis) (U : Set PlaneCoord) (hu : IsOpen U)
    (k l : ℕ) (p : ENNReal) (hp : IsSobolevExponent p)
    (he : ChartSobolevPointwiseCondition k l p) (f : PlaneCoord → ℝ)
    (hf : IsChartSobolev U k p f) : HasChartCkRepresentative U l f :=
  chartEmbedding_of_analysis h U hu k l p hp he f hf

end ImplicitAtlas.Full.EL
end
