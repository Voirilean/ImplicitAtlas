import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
example : Prop := AsymptoticAnalysis
example (h : AsymptoticAnalysis) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (J : V →ₗ[ℝ] V) : BubbleSpectrumClaim J := bubbleSpectrum_of_analysis h J

end ImplicitAtlas.Full.EL
end
