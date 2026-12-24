import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AT.ArnoldStatement
import ImplicitAtlas.Specs.Full.WT.FamilyIndependence
import ImplicitAtlas.Specs.Full.FC.SphereCoefficients

noncomputable section
namespace ImplicitAtlas.Full.FC

open CategoryTheory
example (X : WT.ClosedTarget) : periods X =
    AddSubgroup.closure {a | ∃ (f : globe ⟶ X.space) (u : HZ globe 2),
      HomologicalComplex.homologyMap ((HA.singularFunctor ℤ).map f) 2 u = a} := rfl
example (X : WT.ClosedTarget) : coeff X =
    {c : ↥(periods X) → ℚ // FA.novikovFinite (fun a => 2 * firstPair X a) (areaPair X) c} := rfl

end ImplicitAtlas.Full.FC
end
