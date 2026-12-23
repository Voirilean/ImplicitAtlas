import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.SA.SectionComparison
import ImplicitAtlas.Specs.Full.WT.StableInput

noncomputable section
namespace ImplicitAtlas.Full.WT

variable (P : Input)
example : 2 * P.g + P.n > 2 := P.stable
example (J : Tame P.X) (x : P.X.space) : GW.tameFiber (P.X.omega x) (J.val x) := J.property.2 x
example (x : P.X.space) : GW.symplecticFiber (P.X.omega x) := P.X.symplectic x
example : ((HA.singularFunctor ℤ).obj P.X.space).homology 2 := P.beta
example : degree P = (6 * (P.g : ℤ) - 6 + 2 * (P.n : ℤ)) +
    (1 - (P.g : ℤ)) * (P.X.dim : ℤ) + 2 * cOnePair P := rfl
example : Output P =
    ((chainRegrade 0).obj ((HA.singularFunctor ℚ).obj
      (TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space))))).homology (-(degree P)) := rfl

end ImplicitAtlas.Full.WT
end
