import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev
import ImplicitAtlas.Specs.Full.AN.BasedSection

noncomputable section
namespace ImplicitAtlas.Full.AN

variable {W Y Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
example (F : W → Y) (v : W) : v ∈ basedKernel F ↔ (fderiv ℝ F 0) v = 0 := Iff.rfl
example (F : W → Y) (pr : W →L[ℝ] Z) : jointRegular F pr ↔
    DifferentiableAt ℝ F 0 ∧ Function.Surjective (fun v : W => ((fderiv ℝ F 0) v, pr v)) :=
  Iff.rfl

end ImplicitAtlas.Full.AN
end
