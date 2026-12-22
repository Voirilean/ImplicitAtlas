import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.BasedSection
import ImplicitAtlas.Specs.Full.AN.NeumannCorrection

noncomputable section
namespace ImplicitAtlas.Full.AN

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example (D : W →L[ℝ] Y) (T : Y →L[ℝ] W) (y : Y) :
    correctedValue D T y = T (∑' n : ℕ, (fun z : Y => z - D (T z))^[n] y) := rfl
example {Z : Type} [Zero Z] (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (L : W → Z) :
    normalizedInverse D Q L ↔ (∀ y, D (Q y) = y) ∧ ∀ y, L (Q y) = 0 := Iff.rfl

end ImplicitAtlas.Full.AN
end
