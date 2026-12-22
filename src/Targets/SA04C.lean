import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.NerveComplex
import ImplicitAtlas.Impl.Full.SA.NerveBoundaryMap
import ImplicitAtlas.Impl.Full.SA.NerveMapComposition
import ImplicitAtlas.Specs.Full.SA.ConstantNerveSystem
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example (a : NerveArrow P Q) : nerveComplex R P ⟶ nerveComplex R Q := nerveChainMap R a
example (a : NerveArrow P Q) (p : ℕ) (x : (nerveComplex R P).X (-(p : ℤ))) : nerveCoordinates R Q p ((nerveChainMap R a).f (-(p : ℤ)) x) = nerveMap R a p (nerveCoordinates R P p x) := nerveChainMap_apply R a p x
example (X : Type) [TopologicalSpace X] : InverseComplex R (Pieces X) := nerveSystem R X
example (X : Type) [TopologicalSpace X] (P : Pieces X) (p : ℕ) : ((nerveSystem R X).obj P).X (-(p : ℤ)) ≃ₗ[R] (nerveFaces P p →₀ R) := nerveBasis R X P p
example {P P' : Pieces X} (h : P ≤ P') (p : ℕ) (x : ((nerveSystem R X).obj P').X (-(p : ℤ))) : nerveBasis R X P p (((nerveSystem R X).step h).f (-(p : ℤ)) x) = nerveMap R (NerveArrow.refine h) p (nerveBasis R X P' p x) := nerveBasis_step R h p x
example (f : C(X,Y)) : derivedLimit (nerveSystem R X) ⟶ derivedLimit (nerveSystem R Y) := steenrodPush R f
example (X : Type) [TopologicalSpace X] : steenrodPush R (ContinuousMap.id X) = 𝟙 _ := steenrodPush_id R X
example (f : C(X,Y)) (g : C(Y,Z)) : steenrodPush R (g.comp f) = steenrodPush R f ≫ steenrodPush R g := steenrodPush_comp R f g
end ImplicitAtlas.Full.SA
end
