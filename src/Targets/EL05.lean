import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant

noncomputable section
namespace ImplicitAtlas.Full.EL

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example (D : W →L[ℝ] Y) : determinantModel D =
    (AlternatingMap ℝ (operatorKernel D) ℝ (Fin (Module.finrank ℝ (operatorKernel D))) →ₗ[ℝ]
      AlternatingMap ℝ (operatorCokernel D) ℝ (Fin (Module.finrank ℝ (operatorCokernel D)))) := rfl
example {F : Type} [AddCommGroup F] [Module ℝ F]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (a : F) (w : W) :
    stabilizedValue D L (a,w) = L a + D w := rfl

end ImplicitAtlas.Full.EL
end
