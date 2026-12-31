import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceHom
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural

/-! Pardon, arXiv:1309.2370v6, §7.3 and §8.7: the morphisms of MF-sets of a face and of a
product commute, by the face–product laws of the underlying F-module. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Points of a tensor product of spaces -/

theorem tensorHomeo_tensor {A A' B B' : TopCat.{0}} (f : A ⟶ A') (g : B ⟶ B') (z : ↥(A ⊗ B)) :
    FA.TopCat.tensorHomeo A' B' ((f ⊗ g) z) =
      (f (FA.TopCat.tensorHomeo A B z).1, g (FA.TopCat.tensorHomeo A B z).2) := by
  change (TopCat.prodIsoProd A' B').hom ((Limits.prod.map f g) z) =
    (f ((TopCat.prodIsoProd A B).hom z).1, g ((TopCat.prodIsoProd A B).hom z).2)
  rw [TopCat.prodIsoProd_hom_apply, TopCat.prodIsoProd_hom_apply]
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (Limits.prod.map_fst f g) z
  · exact ConcreteCategory.congr_hom (Limits.prod.map_snd f g) z

theorem whiskerRight_point {A A' B : TopCat.{0}} (f : A ⟶ A') (a : ↥A) (b : ↥B) :
    (f ▷ B) ((FA.TopCat.tensorHomeo A B).symm (a, b)) =
      (FA.TopCat.tensorHomeo A' B).symm (f a, b) := by
  apply (FA.TopCat.tensorHomeo A' B).injective
  rw [Homeomorph.apply_symm_apply, ← MonoidalCategory.tensorHom_id, tensorHomeo_tensor,
    Homeomorph.apply_symm_apply]
  rfl

theorem whiskerLeft_point {A B B' : TopCat.{0}} (f : B ⟶ B') (a : ↥A) (b : ↥B) :
    (A ◁ f) ((FA.TopCat.tensorHomeo A B).symm (a, b)) =
      (FA.TopCat.tensorHomeo A B').symm (a, f b) := by
  apply (FA.TopCat.tensorHomeo A B').injective
  rw [Homeomorph.apply_symm_apply, ← MonoidalCategory.id_tensorHom, tensorHomeo_tensor,
    Homeomorph.apply_symm_apply]
  rfl

/-! ### Morphisms of MF-sets with the same index map and the same maps of points -/

theorem faceHom_ext_of_surjective {I I' : Type} {Y : FaceIndex I} {Y' : FaceIndex I'}
    (hs : ∀ i, Function.Surjective (Y.obj i).strat) {φ ψ : Y.Hom Y'} (hφ : φ.Valid)
    (hψ : ψ.Valid) (hfun : φ.toFun = ψ.toFun)
    (hcell : ∀ i x, HEq (φ.cellMap i x) (ψ.cellMap i x)) : φ = ψ := by
  obtain ⟨f, g, k⟩ := φ
  obtain ⟨f', g', k'⟩ := ψ
  change f = f' at hfun
  subst hfun
  have hg : g = g' := funext fun i => Equiv.ext fun x => eq_of_heq (hcell i x)
  subst hg
  have hk : k = k' := funext fun i => RelIso.ext fun s => by
    obtain ⟨x, hx⟩ := hs i s
    subst hx
    exact ((hφ.1 i).2.2.1 x).symm.trans ((hψ.1 i).2.2.1 x)
  subst hk
  rfl

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

section ProdHom
variable {T T' X X' Y Y' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}

/-- The morphism of MF-sets of a product, used by every product step. -/
def pm (d : FA.ProdDatum T X Y) :
    {φ : ((c.Y.mf X).toFaceIndex.prod (c.Y.mf Y).toFaceIndex).Hom (c.Y.mf T).toFaceIndex //
      φ.Valid} :=
  prodMorAt c.Y c.prodMor (fun t k q hl hr => (c.prodMor_spec t k q hl hr).1) d

theorem pm_point (d : FA.ProdDatum T X Y) (i j) (x : (c.Y.mf X).toFaceIndex.cell i)
    (y : (c.Y.mf Y).toFaceIndex.cell j) :
    c.Y.point T (c.Y.toFModuleData.prodMap d
        ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj X) (c.Y.toFModuleData.obj Y)).symm
          ((c.Y.point X).symm ⟨i, x⟩, (c.Y.point Y).symm ⟨j, y⟩))) =
      ⟨(pm c d).1.toFun (i, j), (pm c d).1.cellMap (i, j) (x, y)⟩ := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have e : c.Y.toFModuleData.prodMap (T := T) ⟨k, q, hl, hr, rfl, rfl⟩ =
      c.Y.toFModuleData.prod T k q hl hr := by
    simp [FA.FModuleData.prodMap]
  rw [e]
  exact (c.prodMor_spec T k q hl hr).2 i j x y

/-- The product and face morphisms commute for a face of the left factor. -/
theorem mor_prod_face_left (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X X')
    (d' : FA.ProdDatum T' X' Y) (e' : FA.FaceDatum T T')
    (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val) :
    (mu c e').1.comp (pm c d').1 =
      (pm c d).1.comp (prodHom (mu c e).1 (FaceIndex.Hom.id (c.Y.mf Y).toFaceIndex)) := by
  have key : ∀ (i : c.Y.Idx X') (j : c.Y.Idx Y) (x : (c.Y.mf X').toFaceIndex.cell i)
      (y : (c.Y.mf Y).toFaceIndex.cell j),
      (⟨(mu c e').1.toFun ((pm c d').1.toFun (i, j)),
          (mu c e').1.cellMap _ ((pm c d').1.cellMap (i, j) (x, y))⟩ :
          Σ k, (c.Y.mf T).toFaceIndex.cell k) =
        ⟨(pm c d).1.toFun ((mu c e).1.toFun i, j),
          (pm c d).1.cellMap _ ((mu c e).1.cellMap i x, y)⟩ := by
    intro i j x y
    have e1 : (c.Y.point T').symm ⟨(pm c d').1.toFun (i, j), (pm c d').1.cellMap (i, j) (x, y)⟩ =
        c.Y.toFModuleData.prodMap d'
          ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj X') (c.Y.toFModuleData.obj Y)).symm
            ((c.Y.point X').symm ⟨i, x⟩, (c.Y.point Y).symm ⟨j, y⟩)) := by
      rw [← pm_point c d', Homeomorph.symm_apply_apply]
    have e2 : (c.Y.point X).symm ⟨(mu c e).1.toFun i, (mu c e).1.cellMap i x⟩ =
        c.Y.toFModuleData.faceMap e ((c.Y.point X').symm ⟨i, x⟩) := by
      rw [← mu_point c e, Homeomorph.symm_apply_apply]
    rw [← mu_point c e', ← pm_point c d, e1, e2, ← whiskerRight_point]
    exact congrArg (c.Y.point T)
      (congrArg (fun f => f
        ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj X') (c.Y.toFModuleData.obj Y)).symm
          ((c.Y.point X').symm ⟨i, x⟩, (c.Y.point Y).symm ⟨j, y⟩)))
        (c.Y.toFModule.prod_face_left d e d' e' h₁ h₂)).symm
  have hs : ∀ p, Function.Surjective
      (((c.Y.mf X').toFaceIndex.prod (c.Y.mf Y).toFaceIndex).obj p).strat := by
    intro p s
    obtain ⟨x, hx⟩ := ((c.Y.mf X').valid.1 p.1).strat_surjective s.1
    obtain ⟨y, hy⟩ := ((c.Y.mf Y).valid.1 p.2).strat_surjective s.2
    exact ⟨(x, y), Prod.ext hx hy⟩
  have hne : ∀ p : c.Y.Idx X' × c.Y.Idx Y, Nonempty ((c.Y.mf X').toFaceIndex.cell p.1 ×
      (c.Y.mf Y).toFaceIndex.cell p.2) := by
    intro p
    obtain ⟨x, _⟩ := ((c.Y.mf X').valid.1 p.1).strat_surjective
      ((c.Y.mf X').toFaceIndex.obj p.1).top
    obtain ⟨y, _⟩ := ((c.Y.mf Y).valid.1 p.2).strat_surjective
      ((c.Y.mf Y).toFaceIndex.obj p.2).top
    exact ⟨(x, y)⟩
  refine faceHom_ext_of_surjective hs (valid_comp (mu c e').2 (pm c d').2)
    (valid_comp (pm c d).2 (valid_prodHom _ _ (mu c e).2 (valid_id (c.Y.mf Y))))
    (funext fun p => ?_) (fun p x => ?_)
  · obtain ⟨x⟩ := hne p
    exact (Sigma.mk.inj_iff.1 (key p.1 p.2 x.1 x.2)).1
  · exact (Sigma.mk.inj_iff.1 (key p.1 p.2 x.1 x.2)).2

/-- The product and face morphisms commute for a face of the right factor. -/
theorem mor_prod_face_right (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y Y')
    (d' : FA.ProdDatum T' X Y') (e' : FA.FaceDatum T T')
    (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val) :
    (mu c e').1.comp (pm c d').1 =
      (pm c d).1.comp (prodHom (FaceIndex.Hom.id (c.Y.mf X).toFaceIndex) (mu c e).1) := by
  have key : ∀ (i : c.Y.Idx X) (j : c.Y.Idx Y') (x : (c.Y.mf X).toFaceIndex.cell i)
      (y : (c.Y.mf Y').toFaceIndex.cell j),
      (⟨(mu c e').1.toFun ((pm c d').1.toFun (i, j)),
          (mu c e').1.cellMap _ ((pm c d').1.cellMap (i, j) (x, y))⟩ :
          Σ k, (c.Y.mf T).toFaceIndex.cell k) =
        ⟨(pm c d).1.toFun (i, (mu c e).1.toFun j),
          (pm c d).1.cellMap _ (x, (mu c e).1.cellMap j y)⟩ := by
    intro i j x y
    have e1 : (c.Y.point T').symm ⟨(pm c d').1.toFun (i, j), (pm c d').1.cellMap (i, j) (x, y)⟩ =
        c.Y.toFModuleData.prodMap d'
          ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj X) (c.Y.toFModuleData.obj Y')).symm
            ((c.Y.point X).symm ⟨i, x⟩, (c.Y.point Y').symm ⟨j, y⟩)) := by
      rw [← pm_point c d', Homeomorph.symm_apply_apply]
    have e2 : (c.Y.point Y).symm ⟨(mu c e).1.toFun j, (mu c e).1.cellMap j y⟩ =
        c.Y.toFModuleData.faceMap e ((c.Y.point Y').symm ⟨j, y⟩) := by
      rw [← mu_point c e, Homeomorph.symm_apply_apply]
    rw [← mu_point c e', ← pm_point c d, e1, e2, ← whiskerLeft_point]
    exact congrArg (c.Y.point T)
      (congrArg (fun f => f
        ((FA.TopCat.tensorHomeo (c.Y.toFModuleData.obj X) (c.Y.toFModuleData.obj Y')).symm
          ((c.Y.point X).symm ⟨i, x⟩, (c.Y.point Y').symm ⟨j, y⟩)))
        (c.Y.toFModule.prod_face_right d e d' e' h₁ h₂)).symm
  have hs : ∀ p, Function.Surjective
      (((c.Y.mf X).toFaceIndex.prod (c.Y.mf Y').toFaceIndex).obj p).strat := by
    intro p s
    obtain ⟨x, hx⟩ := ((c.Y.mf X).valid.1 p.1).strat_surjective s.1
    obtain ⟨y, hy⟩ := ((c.Y.mf Y').valid.1 p.2).strat_surjective s.2
    exact ⟨(x, y), Prod.ext hx hy⟩
  have hne : ∀ p : c.Y.Idx X × c.Y.Idx Y', Nonempty ((c.Y.mf X).toFaceIndex.cell p.1 ×
      (c.Y.mf Y').toFaceIndex.cell p.2) := by
    intro p
    obtain ⟨x, _⟩ := ((c.Y.mf X).valid.1 p.1).strat_surjective
      ((c.Y.mf X).toFaceIndex.obj p.1).top
    obtain ⟨y, _⟩ := ((c.Y.mf Y').valid.1 p.2).strat_surjective
      ((c.Y.mf Y').toFaceIndex.obj p.2).top
    exact ⟨(x, y)⟩
  refine faceHom_ext_of_surjective hs (valid_comp (mu c e').2 (pm c d').2)
    (valid_comp (pm c d).2 (valid_prodHom _ _ (valid_id (c.Y.mf X)) (mu c e).2))
    (funext fun p => ?_) (fun p x => ?_)
  · obtain ⟨x⟩ := hne p
    exact (Sigma.mk.inj_iff.1 (key p.1 p.2 x.1 x.2)).1
  · exact (Sigma.mk.inj_iff.1 (key p.1 p.2 x.1 x.2)).2

end ProdHom

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
