import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example : Prop := DeterminantFamilyAnalysis
example (h : DeterminantFamilyAnalysis) [CompleteSpace W] [CompleteSpace Y]
    (D : Set.Icc (0 : ℝ) 1 → W →L[ℝ] Y) (hc : Continuous D)
    (hf : ∀ t, fredholmCondition (D t)) :
    ∃ (n : ℕ) (L : (Fin n → ℝ) →ₗ[ℝ] Y), ∀ t, Function.Surjective (stabilizedValue (D t) L) :=
  intervalStabilization_of_analysis h D hc hf

end ImplicitAtlas.Full.EL
end
