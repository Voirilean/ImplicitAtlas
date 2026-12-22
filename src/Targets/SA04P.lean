import Mathlib
import ImplicitAtlas.Specs.Full.SA.NerveOperators
import ImplicitAtlas.Specs.Full.SA.RelativeSteenrodCone
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA
variable (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {P : Pieces X} {Q : Pieces Y} {U : Pieces Z}
example {A B : CochainComplex (ModuleCat.{0} R) ℤ} (i : A ⟶ B) (d : ℤ) : ModuleCat.{0} R := relativeSteenrodH R i d
example {A B : CochainComplex (ModuleCat.{0} R) ℤ} (i : A ⟶ B) (d : ℤ) : relativeSteenrodH R i d ⟶ A.homology (-(d-1)) := steenrodConnecting R i d
example {A B C D : CochainComplex (ModuleCat.{0} R) ℤ} (i : A ⟶ B) (j : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) (h : i ≫ b = a ≫ j) : CochainComplex.mappingCone i ⟶ CochainComplex.mappingCone j := relativeConeMap R i j a b h
end ImplicitAtlas.Full.SA
end
