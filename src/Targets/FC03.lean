import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FC.FloerVertex
import ImplicitAtlas.Specs.Full.FC.CalculationStatement

noncomputable section
namespace ImplicitAtlas.Full.FC

open scoped DirectSum
example (X : WT.ClosedTarget) : totalIntegral X =
    ⨁ k : ℕ, ↥(((HA.singularFunctor ℤ).obj X.space).homology k) := rfl
example : calculationTheorem ↔
    ∀ X : WT.ClosedTarget, Nonempty (Vertex X) ∧ ∀ v : Vertex X,
      Nonempty (Fintype (orbits X v)) ∧ Nonempty (liftData X v) ∧
      ∀ [Fintype (orbits X v)] (l : liftData X v),
        (∀ c, differential X v l (differential X v l c) = 0) ∧
        Nonempty (floerH X v l ≃ₗ[coeff X] TensorProduct ℤ (coeff X) (totalIntegral X)) := Iff.rfl

end ImplicitAtlas.Full.FC
end
