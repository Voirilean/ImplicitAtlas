import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.LocalEquations

noncomputable section
namespace ImplicitAtlas.Full.AN

variable {U V : Type} [AddCommGroup V] [Module ℝ V]
example (j : U → U) (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = (1 / 2 : ℝ) • (du v + J (du (j v))) + L v := rfl
example (j : U → U) (J : V → V) (du L : U → V) (dt : U → ℝ) (Xh : V) (v : U) :
    floerResidual j J du L dt Xh v =
    (1 / 2 : ℝ) • ((du v + (2 * dt v) • Xh + L v) +
      J (du (j v) + (2 * dt (j v)) • Xh + L (j v))) := rfl

end ImplicitAtlas.Full.AN
end
