import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.MC.SignedMorseDifferential
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison

noncomputable section
namespace ImplicitAtlas.Full.MC

open CategoryTheory TopCat AlgebraicTopology
example (k : ℕ) : integralSingularH k =
    TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (ModuleCat.free ℤ) ⋙
      alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) k :=
  rfl
example {P G : Type} (ind : P → ℤ) (period : G → ℤ) (p : P) (g : G) :
    cappedIndex ind period (p,g) = ind p + period g := rfl

end ImplicitAtlas.Full.MC
end
