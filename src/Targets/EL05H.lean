import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example : Prop := FloerHoferAnalysis
example {K V : Type} [AddCommGroup K] [Module ℝ K] [AddCommGroup V] [Module ℝ V]
    (g : V →ₗ[ℝ] W) (p : W →ₗ[ℝ] K) (x : V) :
    projectPregluing g p x = p (g x) := rfl

end ImplicitAtlas.Full.EL
end
