import Mathlib

/-!
# Inverse systems of cochain complexes

Pardon, Appendix A.9.2, Definition A.9.5. In (A.9.3), the coefficient
of a weak chain is taken at its first vertex. Deleting that vertex
therefore calls for a chain map from the second vertex to the first.
-/

noncomputable section

namespace ImplicitAtlas.Full.SA

open CategoryTheory Opposite

/-- A diagram of cochain complexes with contravariant transition maps. -/
structure InverseComplex (R I : Type) [CommRing R] [Preorder I] where
  obj : I → CochainComplex (ModuleCat.{0} R) ℤ
  step : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  step_id : ∀ i, step (le_refl i) = 𝟙 (obj i)
  step_comp : ∀ {i j k : I} (h : i ≤ j) (g : j ≤ k), step g ≫ step h = step (h.trans g)

namespace InverseComplex

variable {R I : Type} [CommRing R] [Preorder I]

/-- Read the system as a diagram on the opposite preorder. -/
def toFunctor (F : InverseComplex R I) : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj i := F.obj i.unop
  map f := F.step (leOfHom f.unop)
  map_id i := F.step_id i.unop
  map_comp f g := (F.step_comp (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp] theorem toFunctor_obj (F : InverseComplex R I) (i : I) :
    F.toFunctor.obj (op i) = F.obj i := rfl

@[simp] theorem toFunctor_map (F : InverseComplex R I) {i j : I} (h : i ≤ j) :
    F.toFunctor.map (homOfLE h).op = F.step h := rfl

/-- Extract transition maps by reversing the arrows of the index preorder. -/
def ofFunctor (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) : InverseComplex R I where
  obj i := M.obj (op i)
  step h := M.map (homOfLE h).op
  step_id i := M.map_id (op i)
  step_comp h g := (M.map_comp (homOfLE g).op (homOfLE h).op).symm

@[simp] theorem ofFunctor_obj (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (i : I) :
    (ofFunctor M).obj i = M.obj (op i) := rfl

@[simp] theorem ofFunctor_step (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    {i j : I} (h : i ≤ j) :
    (ofFunctor M).step h = M.map (homOfLE h).op := rfl

@[simp] theorem toFunctor_ofFunctor (M : Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) :
    (ofFunctor M).toFunctor = M := rfl

@[simp] theorem ofFunctor_toFunctor (F : InverseComplex R I) :
    ofFunctor F.toFunctor = F := rfl

/-- A map of inverse systems as in Lemma A.9.8, before any further
condition is imposed on the individual chain maps. -/
@[ext] structure Hom (F G : InverseComplex R I) where
  app : ∀ i, F.obj i ⟶ G.obj i
  comm : ∀ {i j : I} (h : i ≤ j), F.step h ≫ app i = app j ≫ G.step h

variable {F G H K : InverseComplex R I}

/-- Pointwise identity. -/
def Hom.id (F : InverseComplex R I) : Hom F F where
  app i := 𝟙 (F.obj i)
  comm h := by simp

/-- Pointwise composition, with the transition square obtained by pasting. -/
def Hom.comp (α : Hom F G) (β : Hom G H) : Hom F H where
  app i := α.app i ≫ β.app i
  comm h := by rw [← Category.assoc, α.comm h, Category.assoc, β.comm h, Category.assoc]

@[simp] theorem Hom.id_comp (α : Hom F G) : (Hom.id F).comp α = α := by
  apply Hom.ext
  funext i
  exact Category.id_comp (α.app i)

@[simp] theorem Hom.comp_id (α : Hom F G) : α.comp (Hom.id G) = α := by
  apply Hom.ext
  funext i
  exact Category.comp_id (α.app i)

theorem Hom.assoc (α : Hom F G) (β : Hom G H) (γ : Hom H K) :
    (α.comp β).comp γ = α.comp (β.comp γ) := by
  apply Hom.ext
  funext i
  exact Category.assoc (α.app i) (β.app i) (γ.app i)

instance : Category (InverseComplex R I) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

end InverseComplex
end ImplicitAtlas.Full.SA
end
