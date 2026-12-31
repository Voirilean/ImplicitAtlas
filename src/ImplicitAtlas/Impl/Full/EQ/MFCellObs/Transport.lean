import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsLaws

noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
namespace ImplicitAtlas.Impl.Full.EQ.MFCellObs
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4000
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
open CellSteps
variable {R : Type} [CommRing R]

open HA
section
variable {A B C X Y Z U V T : HA.ComplexOf R}

/-- Cancel the maps chosen at the intermediate model before reading another component. -/
theorem postIso {S : Type} [PartialOrder S] [Fintype S] (D : HA.Diagram R S)
    (K : S → HA.ComplexOf R) (e : ∀ s u (h : s ≤ u), D.obj s u h ≅ K u)
    {s s' u u' : S} {h : s ≤ u} {h' : s' ≤ u'} (hs : s = s') (hu : u = u')
    (l : A ⟶ B) {f : B ⟶ K u} {g : B ⟶ K u'} (he : HEq f g) :
    HEq (l ≫ f ≫ (e s u h).inv) (l ≫ g ≫ (e s' u' h').inv) := by
  subst s' u'
  rw [eq_of_heq he]

theorem cancelMid (a : A ⟶ X) (b : B ≅ Y) (c : C ⟶ T)
    (f : X ⟶ Y) (g : Y ⟶ C) :
    (a ≫ f ≫ b.inv) ≫ (b.hom ≫ g ≫ c) = a ≫ (f ≫ g) ≫ c := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem cancelLeft (a : A ⟶ X) (b : B ≅ Y) (c : C ⟶ Z) (d : V ⟶ T)
    (f : X ⟶ Y) (g : tensorCx Y Z ⟶ V) :
    tensorMap (a ≫ f ≫ b.inv) (𝟙 C) ≫ tensorMap b.hom c ≫ g ≫ d =
      tensorMap a c ≫ (tensorMap f (𝟙 Z) ≫ g) ≫ d := by
  rw [← Category.assoc, ← tensorMap_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp, Category.assoc (tensorMap f _),
    ← Category.assoc (tensorMap a c), ← tensorMap_comp, Category.comp_id]

theorem cancelRight (a : A ⟶ X) (b : B ≅ Y) (c : C ⟶ Z) (d : V ⟶ T)
    (f : X ⟶ Y) (g : tensorCx Z Y ⟶ V) :
    tensorMap (𝟙 C) (a ≫ f ≫ b.inv) ≫ tensorMap c b.hom ≫ g ≫ d =
      tensorMap c a ≫ (tensorMap (𝟙 Z) f ≫ g) ≫ d := by
  rw [← Category.assoc, ← tensorMap_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp, Category.assoc (tensorMap _ f),
    ← Category.assoc (tensorMap c a), ← tensorMap_comp, Category.comp_id]

theorem auxAssoc (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) :
    (assocIso A B C).inv ≫ tensorMap (tensorMap a b) c =
      tensorMap a (tensorMap b c) ≫ (assocIso X Y Z).inv := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact (bwdAux_natural a b c i w).symm

theorem cancelTriple (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) (d : U ≅ V)
    {P : HA.ComplexOf R} (e : P ⟶ T) (f : tensorCx X Y ⟶ V) (g : tensorCx V Z ⟶ P) :
    (assocIso A B C).inv ≫ tensorMap (tensorMap a b ≫ f ≫ d.inv) (𝟙 C) ≫
      tensorMap d.hom c ≫ g ≫ e =
    tensorMap a (tensorMap b c) ≫ ((assocIso X Y Z).inv ≫ tensorMap f (𝟙 Z) ≫ g) ≫ e := by
  rw [cancelLeft, ← Category.assoc, auxAssoc]
  simp only [Category.assoc]

end
end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

