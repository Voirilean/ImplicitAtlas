import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.ThickenedEquation
import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.GW.VerticalRegularity

noncomputable section
namespace ImplicitAtlas.Full.GW

example {C U E Y : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : U × E → Y) (p : U × E) (aut : Set (Equiv.Perm C)) :
    verticalRegular F p aut ↔
    F p = 0 ∧ Function.Surjective (fderiv ℝ F p) ∧ ∀ e ∈ aut, e = Equiv.refl C := Iff.rfl
example (g n realDimX : ℕ) (c₁β : ℤ) : virtualDimension g n realDimX c₁β =
    (6 * (g : ℤ) - 6 + 2 * (n : ℤ)) + (1 - (g : ℤ)) * (realDimX : ℤ) + 2 * c₁β := rfl

end ImplicitAtlas.Full.GW
end
