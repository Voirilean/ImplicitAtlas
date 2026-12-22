import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.GluingGerm
import ImplicitAtlas.Specs.Full.AN.GluingOrientation

noncomputable section
namespace ImplicitAtlas.Full.AN

example (m g d c e l : ℤ) : gwRegularDimension m g d c e l =
    m + (1 - g) * d + 2 * c + e - 2 * l := rfl
example {n : ℕ} (i : Fin (n+1)) : concatSign (n := n) i = (-1 : ℤ) ^ (i.val+1) := rfl
example {n : ℕ} (i : {j : Fin (n+1) // 0 < j.val ∧ j.val < n}) :
    deletionSign (n := n) i = (-1 : ℤ) ^ i.val.val := rfl
example {K W Y : Type} [AddCommGroup W] (preglue : K → W) (D : W → Y)
    (Q : Y → W) (κ : K) :
    kernelProjection D Q (preglue κ) = preglue κ - Q (D (preglue κ)) := rfl

end ImplicitAtlas.Full.AN
end
