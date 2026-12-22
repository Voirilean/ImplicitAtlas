import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

noncomputable section
namespace ImplicitAtlas.Full.HA

open scoped DirectSum
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
example (F : KComplex R X) (q : ℤ) :
    sumCovers F q = (⨁ U : CoverIndex X, ↥((compactTotal U.2 F).homology q)) := rfl
example (F : KComplex R X) (q : ℤ) :
    compactCechH F q = (sumCovers F q ⧸ refinementRelations F q) := rfl
example (F : KComplex R X) : comparison F ↔
    ∀ q : ℤ, Function.Bijective (augment F q) ∧
      Function.Bijective (coefficient (truncArrow F) q) ∧
      Function.Bijective (coefficient (zeroArrow F) q) := Iff.rfl

end ImplicitAtlas.Full.HA
end
