import ImplicitAtlas.Specs.Full.EL.StabilizationCharts

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
example : Prop := StabilizationAnalysis
example (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) :
    determinantModel D ≃ₗ[ℝ] stabilizedModel D L := stabilizationChart D L h hs

end ImplicitAtlas.Full.EL
end
