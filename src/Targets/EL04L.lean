import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
variable {ι : Type} [Fintype ι]
example (U : Set PlaneCoord) (u adv : PlaneCoord → ι → ℝ) (η φ : PlaneCoord → ℝ) :
    nodeDefectPairing U u adv η φ =
      (∫ x in U, ∑ a, u x a * adv x a) - ∫ x in U, η x * φ x := rfl
example : Prop := LocalEllipticAnalysis

end ImplicitAtlas.Full.EL
end
