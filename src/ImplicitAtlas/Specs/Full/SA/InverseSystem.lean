import ImplicitAtlas.Impl.Full.SA.InverseSystem.Basic

/-!
# Inverse complexes and their morphisms

Pardon A.9.5 and A.9.8. Both objects and maps are identified with their
diagrammatic counterparts. No restriction is imposed on the cohomology.
-/

noncomputable section

namespace ImplicitAtlas.Full.SA.InverseComplex

open CategoryTheory Opposite

variable {R I : Type} [CommRing R] [Preorder I]
variable {F G H : InverseComplex R I}

/-- The object correspondence for the opposite indexing category. -/
def diagramEquiv : InverseComplex R I ≃ (Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) where
  toFun := toFunctor
  invFun := ofFunctor
  left_inv := ofFunctor_toFunctor
  right_inv := toFunctor_ofFunctor

/-- The transition squares of a map are precisely its naturality squares. -/
def Hom.toNatTrans (α : Hom F G) : F.toFunctor ⟶ G.toFunctor where
  app i := α.app i.unop
  naturality _ _ f := α.comm (leOfHom f.unop)

/-- Read the components of a natural transformation on the original indices. -/
def Hom.ofNatTrans (α : F.toFunctor ⟶ G.toFunctor) : Hom F G where
  app i := α.app (op i)
  comm h := α.naturality (homOfLE h).op

/-- A bijection on maps requiring no invertibility of the components. -/
def homEquiv (F G : InverseComplex R I) : Hom F G ≃ (F.toFunctor ⟶ G.toFunctor) where
  toFun := Hom.toNatTrans
  invFun := Hom.ofNatTrans
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem Hom.toNatTrans_app (α : Hom F G) (i : I) :
    α.toNatTrans.app (op i) = α.app i := rfl

@[simp] theorem Hom.ofNatTrans_app (α : F.toFunctor ⟶ G.toFunctor) (i : I) :
    (Hom.ofNatTrans α).app i = α.app (op i) := rfl

@[simp] theorem Hom.toNatTrans_id (F : InverseComplex R I) :
    (Hom.id F).toNatTrans = 𝟙 F.toFunctor := rfl

@[simp] theorem Hom.toNatTrans_comp (α : Hom F G) (β : Hom G H) :
    (α.comp β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

/-- Package the two correspondences into a functor of diagram categories. -/
def diagram : InverseComplex R I ⥤ (Iᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ) where
  obj := toFunctor
  map α := Hom.toNatTrans α
  map_id := Hom.toNatTrans_id
  map_comp := Hom.toNatTrans_comp

end ImplicitAtlas.Full.SA.InverseComplex
end
