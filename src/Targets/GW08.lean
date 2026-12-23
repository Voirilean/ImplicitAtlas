import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten

noncomputable section
namespace ImplicitAtlas.Full.GW

example {C X D : Type} {n : ℕ} (st : D) (l : Fin n → C) (u : C → X) :
    tautological st l u = (st, fun i => u (l i)) := rfl
example {M Y : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {q : ℤ}
    (F : KPresheaf M) (G : KPresheaf Y)
    (pull : CechH G q →ₗ[ℚ] CechH F q) (vfc : CechH F q →ₗ[ℚ] ℚ) (η : CechH G q) :
    pushedFunctional (q := q) F G pull vfc η = vfc (pull η) := rfl

end ImplicitAtlas.Full.GW
end
