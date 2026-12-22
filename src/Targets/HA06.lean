import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.SheafOperations
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

noncomputable section
namespace ImplicitAtlas.Full.HA

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
example : singularFunctor R =
    TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (ModuleCat.free R) ⋙
      alternatingFaceMapComplex _ := rfl
example (A : Set X) : singularPair R A = cokernel (subspaceChain R A) := rfl
example (n : ℕ) (K : KSet X) :
    localOrientation R n K = (singularPair R K.1ᶜ).homology n := rfl

end ImplicitAtlas.Full.HA
end
