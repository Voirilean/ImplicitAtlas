import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign

noncomputable section
open scoped TensorProduct
namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis
open ImplicitAtlas.Full.EL

/-- The actual recursively defined simplex orientation line, in integral
coordinates. The vertex uses the dual translation line, and each step
tensors with the real orientation line. -/
def simplexCoord : (n : ℕ) → simplexOrientationLine n ≃ₗ[ℤ] ℤ
  | 0 => MC.MorseOrientation.negativeEquiv
  | n+1 => MC.MorseOrientation.tensorCoord MC.MorseOrientation.realTriv (simplexCoord n)

theorem simplexCoord_generator (n : ℕ) : simplexCoord n (standardGenerator n) = 1 := by
  induction n with
  | zero =>
    change MC.MorseOrientation.negativeEquiv (orientationEval (1 : ℝ)) = 1
    exact MC.MorseOrientation.right_dual
  | succ n ih =>
    change MC.MorseOrientation.tensorCoord MC.MorseOrientation.realTriv (simplexCoord n)
      (standardReal ⊗ₜ[ℤ] standardGenerator n) = 1
    rw [MC.MorseOrientation.tensorCoord_tmul, ih, mul_one]
    exact MC.MorseOrientation.realTriv.apply_symm_apply 1

theorem simplexOrientationLines : ∀ (n : ℕ), IsOrientationLine (simplexOrientation n) :=
  fun n => ⟨simplexCoord n⟩

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis
end
