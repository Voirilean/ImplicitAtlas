import Mathlib
import ImplicitAtlas.Specs.Full.EL.FredholmSquare

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
variable {W Y V Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x))
example : fredholmCondition D ↔
    IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) ∧
      FiniteDimensional ℝ (Y ⧸ LinearMap.range D.toLinearMap) := Iff.rfl
example : operatorIndex D =
    (Module.finrank ℝ ↥(LinearMap.ker D.toLinearMap) : ℤ) -
      (Module.finrank ℝ (Y ⧸ LinearMap.range D.toLinearMap) : ℤ) := rfl
example (x : ↥(LinearMap.ker D.toLinearMap)) :
    (squareKernelMap D D' i j h x).val = i x.val :=
  squareKernelMap_val D D' i j h x
example (y : Y) :
    squareCokernelMap D D' i j h ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range D'.toLinearMap).mkQ (j y) :=
  squareCokernelMap_mk D D' i j h y

end ImplicitAtlas.Full.EL
end
