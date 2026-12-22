import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NeumannCorrection
import ImplicitAtlas.Specs.Full.AN.NewtonPicard

noncomputable section
namespace ImplicitAtlas.Full.AN

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
example (F : W → Y) (r c : ℝ) : quadraticBound F r c ↔
    ∀ x y : W, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(fderiv ℝ F 0) (x - y) - (F x - F y)‖ ≤ c * ‖x - y‖ * (‖x‖ + ‖y‖) := Iff.rfl
example (F : W → Y) (Q : Y →L[ℝ] W) (κ : W) (n : ℕ) :
    newtonSeq F Q κ n = (fun x : W => x - Q (F x))^[n] κ := rfl
example (F : W → Y) (Q : Y →L[ℝ] W) (κ x : W) (r : ℝ) :
    x ∈ smallSolutions F Q κ r ↔ x - κ ∈ Set.range Q ∧ ‖x‖ ≤ r ∧ F x = 0 := Iff.rfl

end ImplicitAtlas.Full.AN
end
