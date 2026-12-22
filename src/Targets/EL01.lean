import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory
example (U : Set PlaneCoord) (v : PlaneCoord) (f g : PlaneCoord → ℝ) :
    chartWeakDeriv U v f g ↔
      LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn g U volume ∧
      ∀ φ : PlaneCoord → ℝ,
        ((∀ m : ℕ, ContDiff ℝ m φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U) →
        (∫ x in U, f x * (fderiv ℝ φ x) v) = -(∫ x in U, g x * φ x) := Iff.rfl

end ImplicitAtlas.Full.EL
end
