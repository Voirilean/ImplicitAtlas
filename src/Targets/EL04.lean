import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Specs.Full.EL.EllipticFredholm

noncomputable section
namespace ImplicitAtlas.Full.EL

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example (D : W →L[ℝ] Y) : fredholmCondition D ↔
    IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) ∧
      FiniteDimensional ℝ (Y ⧸ LinearMap.range D.toLinearMap) := Iff.rfl
example (D : W →L[ℝ] Y) : operatorIndex D =
    (Module.finrank ℝ ↥(LinearMap.ker D.toLinearMap) : ℤ) -
      (Module.finrank ℝ (Y ⧸ LinearMap.range D.toLinearMap) : ℤ) := rfl

end ImplicitAtlas.Full.EL
end
