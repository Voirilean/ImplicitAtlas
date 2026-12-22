import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses
import ImplicitAtlas.Specs.Full.DM.UniversalChart

noncomputable section
namespace ImplicitAtlas.Full.DM

example {C M Γ : Type} [Group Γ] [MulAction Γ C] [MulAction Γ M]
    (π : C → M) (h : ∀ g : Γ, ∀ z, π (g • z) = g • π z)
    (g : Γ) (s : M) (z : {w : C // π w = s}) :
    (carryFiber π h g s z).val = g • z.val := rfl

end ImplicitAtlas.Full.DM
end
