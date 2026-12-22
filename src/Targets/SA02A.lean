import Mathlib
import ImplicitAtlas.Specs.Full.SA.InverseSystem
noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory
variable {R I : Type} [CommRing R] [Preorder I]
example (F : InverseComplex R I) {i j k : I} (h : i ≤ j) (g : j ≤ k) :
    F.step g ≫ F.step h = F.step (h.trans g) := F.step_comp h g
example (F : InverseComplex R I) (i : I) : F.step (le_refl i) = 𝟙 (F.obj i) := F.step_id i
example (F : InverseComplex R I) (i : I) : (InverseComplex.toFunctor F).obj (Opposite.op i) = F.obj i :=
  InverseComplex.toFunctor_obj F i
example (F : InverseComplex R I) {i j : I} (h : i ≤ j) :
    (InverseComplex.toFunctor F).map (homOfLE h).op = F.step h := InverseComplex.toFunctor_map F h
example (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (i : I) :
    (InverseComplex.ofFunctor M).obj i = M.obj (Opposite.op i) := InverseComplex.ofFunctor_obj M i
example (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) {i j : I} (h : i ≤ j) :
    (InverseComplex.ofFunctor M).step h = M.map (homOfLE h).op := InverseComplex.ofFunctor_step M h
example (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    InverseComplex.toFunctor (InverseComplex.ofFunctor M) = M := InverseComplex.toFunctor_ofFunctor M
example (F : InverseComplex R I) : InverseComplex.ofFunctor (InverseComplex.toFunctor F) = F :=
  InverseComplex.ofFunctor_toFunctor F
example (F G : InverseComplex R I) (α : InverseComplex.Hom F G) {i j : I} (h : i ≤ j) :
    F.step h ≫ α.app i = α.app j ≫ G.step h := α.comm h
example (F : InverseComplex R I) (i : I) : (InverseComplex.Hom.id F).app i = 𝟙 (F.obj i) := rfl
example (F G H : InverseComplex R I) (α : InverseComplex.Hom F G) (β : InverseComplex.Hom G H)
    (i : I) : (InverseComplex.Hom.comp α β).app i = α.app i ≫ β.app i := rfl
end ImplicitAtlas.Full.SA
end
