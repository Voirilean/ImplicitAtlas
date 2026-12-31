import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc.Basic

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

section
variable {I J K : Type} {U : FaceIndex I} {V : FaceIndex J} {W : FaceIndex K}

private def FullCells (U : FaceIndex I) := ∀ i, Function.Surjective (U.obj i).strat

private theorem fullMF (Y : MFSet I) : FullCells Y.toFaceIndex :=
  fun i => (Y.valid.1 i).strat_surjective

private theorem fullPair (hu : FullCells U) (hv : FullCells V) : FullCells (U.prod V) := by
  rintro ⟨i,j⟩ ⟨s,t⟩
  obtain ⟨x,hx⟩ := hu i s
  obtain ⟨y,hy⟩ := hv j t
  exact ⟨(x,y), Prod.ext hx hy⟩

private def Strat (f : U.Hom V) :=
  ∀ i x, (V.obj (f.toFun i)).strat (f.cellMap i x) = f.stratMap i ((U.obj i).strat x)

private theorem stratValid {f : U.Hom V} (hf : f.Valid) : Strat f :=
  fun i => (hf.1 i).2.2.1

private theorem stratComp {g : V.Hom W} {f : U.Hom V} (hg : Strat g) (hf : Strat f) :
    Strat (g.comp f) := fun i x => (hg _ _).trans (congrArg (g.stratMap _) (hf i x))

private theorem extPoint (hu : FullCells U) {f g : U.Hom V} (hf : Strat f) (hg : Strat g)
    (hp : ∀ i x, (⟨f.toFun i, f.cellMap i x⟩ : Σ j, V.cell j) = ⟨g.toFun i, g.cellMap i x⟩) :
    f = g := by
  obtain ⟨a,b,d⟩ := f
  obtain ⟨a',b',d'⟩ := g
  have ea : a = a' := funext fun i => by
    obtain ⟨x,-⟩ := hu i (U.obj i).top
    exact congrArg Sigma.fst (hp i x)
  subst a'
  have eb : b = b' := funext fun i => Equiv.ext fun x =>
    eq_of_heq (Sigma.mk.inj_iff.1 (hp i x)).2
  subst b'
  have ed : d = d' := funext fun i => RelIso.ext fun s => by
    obtain ⟨x,rfl⟩ := hu i s
    exact (hf i x).symm.trans (hg i x)
  subst d'
  rfl
end

private def pair {X Y : TopCat.{0}} (x : X) (y : Y) : ↥(X ⊗ Y) :=
  (FA.TopCat.tensorHomeo X Y).symm (x,y)

private theorem pairProj {X Y : TopCat.{0}} (x : X) (y : Y) :
    (Limits.prod.fst : X ⊗ Y ⟶ X) (pair x y) = x ∧
    (Limits.prod.snd : X ⊗ Y ⟶ Y) (pair x y) = y := by
  have h : (TopCat.prodIsoProd X Y).hom (pair x y) = (x,y) :=
    (FA.TopCat.tensorHomeo X Y).apply_symm_apply _
  rw [TopCat.prodIsoProd_hom_apply] at h
  exact Prod.mk.inj h

private theorem pairExt {X Y : TopCat.{0}} {u v : ↥(X ⊗ Y)}
    (h : (Limits.prod.fst : X ⊗ Y ⟶ X) u = (Limits.prod.fst : X ⊗ Y ⟶ X) v)
    (k : (Limits.prod.snd : X ⊗ Y ⟶ Y) u = (Limits.prod.snd : X ⊗ Y ⟶ Y) v) : u = v := by
  apply (FA.TopCat.tensorHomeo X Y).injective
  change (TopCat.prodIsoProd X Y).hom u = (TopCat.prodIsoProd X Y).hom v
  rw [TopCat.prodIsoProd_hom_apply, TopCat.prodIsoProd_hom_apply]
  exact Prod.ext h k

private theorem pairMap {X Y U V : TopCat.{0}} (f : X ⟶ U) (g : Y ⟶ V) (x : X) (y : Y) :
    (f ⊗ g) (pair x y) = pair (f x) (g y) := by
  apply pairExt
  · exact (ConcreteCategory.congr_hom (Limits.prod.map_fst f g) (pair x y)).trans
      ((congrArg f (pairProj x y).1).trans (pairProj (f x) (g y)).1.symm)
  · exact (ConcreteCategory.congr_hom (Limits.prod.map_snd f g) (pair x y)).trans
      ((congrArg g (pairProj x y).2).trans (pairProj (f x) (g y)).2.symm)

private theorem pairAssoc {X Y W : TopCat.{0}} (x : X) (y : Y) (w : W) :
    (α_ X Y W).hom (pair (pair x y) w) = pair x (pair y w) := by
  apply pairExt
  · refine (ConcreteCategory.congr_hom (show (α_ X Y W).hom ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.fst from by
        change Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) ≫ Limits.prod.fst = (Limits.prod.fst ≫ Limits.prod.fst : (X ⊗ Y) ⊗ W ⟶ X)
        simp)
      (pair (pair x y) w)).trans ?_
    exact (congrArg (Limits.prod.fst : X ⊗ Y ⟶ X) (pairProj (pair x y) w).1).trans
      ((pairProj x y).1.trans (pairProj x (pair y w)).1.symm)
  · refine Eq.trans ?_ (pairProj x (pair y w)).2.symm
    apply pairExt
    · refine (ConcreteCategory.congr_hom (show (α_ X Y W).hom ≫ Limits.prod.snd ≫ Limits.prod.fst = Limits.prod.fst ≫ Limits.prod.snd from by
        change Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) ≫ Limits.prod.snd ≫ Limits.prod.fst = (Limits.prod.fst ≫ Limits.prod.snd : (X ⊗ Y) ⊗ W ⟶ Y)
        simp)
        (pair (pair x y) w)).trans ?_
      exact (congrArg (Limits.prod.snd : X ⊗ Y ⟶ Y) (pairProj (pair x y) w).1).trans
        ((pairProj x y).2.trans (pairProj y w).1.symm)
    · exact (ConcreteCategory.congr_hom (show (α_ X Y W).hom ≫ Limits.prod.snd ≫ Limits.prod.snd = Limits.prod.snd from by
        change Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd) Limits.prod.snd) ≫ Limits.prod.snd ≫ Limits.prod.snd = (Limits.prod.snd : (X ⊗ Y) ⊗ W ⟶ W)
        simp)
        (pair (pair x y) w)).trans ((pairProj (pair x y) w).2.trans (pairProj y w).2.symm)

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)
local notation "Tr" => FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)
local notation "Dg" => (FA.ResolutionPullback.diagram E c.toSemiMap.toHom)

abbrev fm {T X : Tr} (d : FA.FaceDatum T X) :=
  faceMorAt c.Y c.faceMor (fun t k a b => (c.faceMor_spec t k a b).1) d
abbrev pm {T X Y : Tr} (d : FA.ProdDatum T X Y) :=
  prodMorAt c.Y c.prodMor (fun t k q a b => (c.prodMor_spec t k q a b).1) d

private theorem facePoint {T X : Tr} (d : FA.FaceDatum T X) (i : c.Y.Idx X)
    (x : (c.Y.mf X).toFaceIndex.cell i) :
    (c.Y.point T).symm ⟨(fm c d).1.toFun i, (fm c d).1.cellMap i x⟩ =
      c.Y.toFModuleData.faceMap d ((c.Y.point X).symm ⟨i,x⟩) := by
  obtain ⟨k,h0,hn,rfl⟩ := d
  simp only [FA.FModuleData.faceMap, eqToHom_refl, Category.id_comp]
  exact (c.Y.point T).symm_apply_eq.mpr ((c.faceMor_spec T k h0 hn).2 i x).symm

private theorem prodPoint {T X Y : Tr} (d : FA.ProdDatum T X Y) (i : c.Y.Idx X) (j : c.Y.Idx Y)
    (x : (c.Y.mf X).toFaceIndex.cell i) (y : (c.Y.mf Y).toFaceIndex.cell j) :
    (c.Y.point T).symm ⟨(pm c d).1.toFun (i,j), (pm c d).1.cellMap (i,j) (x,y)⟩ =
      c.Y.toFModuleData.prodMap d (pair ((c.Y.point X).symm ⟨i,x⟩) ((c.Y.point Y).symm ⟨j,y⟩)) := by
  obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
  simp only [FA.FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  exact (c.Y.point T).symm_apply_eq.mpr ((c.prodMor_spec T k q hl hr).2 i j x y).symm

theorem ffMor {T X Y V : Tr} (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y)
    (f : FA.FaceDatum X V) (d : FA.FaceDatum Y V)
    (h₁ : a.k.val < b.k.val) (h₂ : f.k.val = b.k.val - 1) (h₃ : d.k.val = a.k.val) :
    (fm c a).1.comp (fm c f).1 = (fm c b).1.comp (fm c d).1 := by
  refine extPoint (fullMF _) (stratValid (valid_comp (fm c a).2 (fm c f).2))
    (stratValid (valid_comp (fm c b).2 (fm c d).2)) fun i x => ?_
  apply (c.Y.point T).symm.injective
  simp only [FaceIndex.Hom.comp, Equiv.trans_apply, facePoint]
  exact ConcreteCategory.congr_hom (c.Y.face_face a b f d h₁ h₂ h₃) _

theorem leftMor {T X Y U V : Tr} (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X U)
    (d' : FA.ProdDatum V U Y) (e' : FA.FaceDatum T V)
    (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val) :
    (fm c e').1.comp (pm c d').1 = (pm c d).1.comp
      (prodHom (fm c e).1 (FaceIndex.Hom.id (c.Y.mf Y).toFaceIndex)) := by
  refine extPoint (fullPair (fullMF _) (fullMF _))
    (stratValid (valid_comp (fm c e').2 (pm c d').2))
    (stratValid (valid_comp (pm c d).2 (valid_prodHom _ _ (fm c e).2 (valid_id _)))) ?_
  rintro ⟨i,j⟩ ⟨x,y⟩
  apply (c.Y.point T).symm.injective
  change (c.Y.point T).symm ⟨(fm c e').1.toFun ((pm c d').1.toFun (i,j)),
    (fm c e').1.cellMap _ ((pm c d').1.cellMap (i,j) (x,y))⟩ =
    (c.Y.point T).symm ⟨(pm c d).1.toFun ((fm c e).1.toFun i, j),
      (pm c d).1.cellMap ((fm c e).1.toFun i, j) ((fm c e).1.cellMap i x, y)⟩
  rw [facePoint c e', prodPoint c d', prodPoint c d, facePoint c e]
  have h := c.Y.prod_face_left d e d' e' h₁ h₂
  rw [← tensorHom_id] at h
  have hh := ConcreteCategory.congr_hom h (pair ((c.Y.point U).symm ⟨i,x⟩) ((c.Y.point Y).symm ⟨j,y⟩))
  refine hh.symm.trans (congrArg (c.Y.toFModuleData.prodMap d) ?_)
  exact pairMap (c.Y.toFModuleData.faceMap e) (𝟙 (c.Y.obj Y)) _ _

theorem rightMor {T X Y U V : Tr} (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y U)
    (d' : FA.ProdDatum V X U) (e' : FA.FaceDatum T V)
    (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val) :
    (fm c e').1.comp (pm c d').1 = (pm c d).1.comp
      (prodHom (FaceIndex.Hom.id (c.Y.mf X).toFaceIndex) (fm c e).1) := by
  refine extPoint (fullPair (fullMF _) (fullMF _))
    (stratValid (valid_comp (fm c e').2 (pm c d').2))
    (stratValid (valid_comp (pm c d).2 (valid_prodHom _ _ (valid_id _) (fm c e).2))) ?_
  rintro ⟨i,j⟩ ⟨x,y⟩
  apply (c.Y.point T).symm.injective
  change (c.Y.point T).symm ⟨(fm c e').1.toFun ((pm c d').1.toFun (i,j)),
    (fm c e').1.cellMap _ ((pm c d').1.cellMap (i,j) (x,y))⟩ =
    (c.Y.point T).symm ⟨(pm c d).1.toFun (i, (fm c e).1.toFun j),
      (pm c d).1.cellMap (i, (fm c e).1.toFun j) (x, (fm c e).1.cellMap j y)⟩
  rw [facePoint c e', prodPoint c d', prodPoint c d, facePoint c e]
  have h := c.Y.prod_face_right d e d' e' h₁ h₂
  rw [← id_tensorHom] at h
  have hh := ConcreteCategory.congr_hom h (pair ((c.Y.point X).symm ⟨i,x⟩) ((c.Y.point U).symm ⟨j,y⟩))
  refine hh.symm.trans (congrArg (c.Y.toFModuleData.prodMap d) ?_)
  exact pairMap (𝟙 (c.Y.obj X)) (c.Y.toFModuleData.faceMap e) _ _

theorem assocMor {T U V X Y W : Tr} (a : FA.ProdDatum U X Y) (b : FA.ProdDatum T U W)
    (d : FA.ProdDatum V Y W) (e : FA.ProdDatum T X V) :
    (pm c b).1.comp (prodHom (pm c a).1 (FaceIndex.Hom.id (c.Y.mf W).toFaceIndex)) =
      ((pm c e).1.comp (prodHom (FaceIndex.Hom.id (c.Y.mf X).toFaceIndex) (pm c d).1)).comp
        (FaceIndex.assoc (c.Y.mf X).toFaceIndex (c.Y.mf Y).toFaceIndex (c.Y.mf W).toFaceIndex) := by
  refine extPoint (fullPair (fullPair (fullMF _) (fullMF _)) (fullMF _))
    (stratValid (valid_comp (pm c b).2 (valid_prodHom _ _ (pm c a).2 (valid_id _))))
    (stratComp (stratValid (valid_comp (pm c e).2 (valid_prodHom _ _ (valid_id _) (pm c d).2)))
      (fun _ _ => rfl)) ?_
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨x,y⟩,z⟩
  apply (c.Y.point T).symm.injective
  change (c.Y.point T).symm ⟨(pm c b).1.toFun ((pm c a).1.toFun (i,j),k),
    (pm c b).1.cellMap ((pm c a).1.toFun (i,j),k) ((pm c a).1.cellMap (i,j) (x,y),z)⟩ =
    (c.Y.point T).symm ⟨(pm c e).1.toFun (i,(pm c d).1.toFun (j,k)),
    (pm c e).1.cellMap (i,(pm c d).1.toFun (j,k)) (x,(pm c d).1.cellMap (j,k) (y,z))⟩
  rw [prodPoint c b, prodPoint c a, prodPoint c e, prodPoint c d]
  have h := c.Y.assoc a b d e
  rw [← tensorHom_id, ← id_tensorHom] at h
  have hh := ConcreteCategory.congr_hom h (pair
    (pair ((c.Y.point X).symm ⟨i,x⟩) ((c.Y.point Y).symm ⟨j,y⟩)) ((c.Y.point W).symm ⟨k,z⟩))
  refine Eq.trans ?_ (hh.trans ?_)
  · exact congrArg (c.Y.toFModuleData.prodMap b) (pairMap (c.Y.toFModuleData.prodMap a)
      (𝟙 (c.Y.obj W)) _ _).symm
  · apply congrArg (c.Y.toFModuleData.prodMap e)
    refine Eq.trans (congrArg ((𝟙 (c.Y.obj X)) ⊗ c.Y.toFModuleData.prodMap d)
      (pairAssoc _ _ _)) ?_
    exact pairMap (𝟙 (c.Y.obj X)) (c.Y.toFModuleData.prodMap d) _ _

end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

