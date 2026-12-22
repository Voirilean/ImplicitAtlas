import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.SheafOperations
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X]
example (U : TopologicalSpace.Opens X) (K : KSet X) :
    (removeCompact U K : Set X) = (U : Set X) \ K.1 := rfl
example (F : OpenModule R X) (U : TopologicalSpace.Opens X) (K : KSet X) (x : F.obj U) :
    x ∈ supportedSections F U K ↔ offRestriction F U K x = 0 := Iff.rfl

end ImplicitAtlas.Full.HA
end
