import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Trace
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
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
open CellSteps


private theorem extraParts {J K : Type} [DecidableEq K] [Fintype K]
    (r : J → K) [Fintype ↥(Set.range r)] (h : Function.Injective r) :
    Parts r (fun i : NewIdx (Set.range r) => i.val) := by
  refine ⟨h,Subtype.val_injective, fun i j e => (FaceObs.mem_compl_up _ _).1 j.2 ⟨i,e⟩, ?_⟩
  intro k
  by_cases hk : k ∈ Set.range r
  · exact .inl hk
  · exact .inr ⟨⟨k,(FaceObs.mem_compl_up _ _).2 hk⟩, rfl⟩

private abbrev One := ↥(Finset.univ : Finset Unit)

private def box {V : Type} (x : V) : Box := pack (fun _ : One => x)

private theorem box_heq {V W : Type} {x : V} {y : W} (h : HEq x y) : box x = box y := by
  cases h
  rfl

private theorem box_inj {V : Type} {x y : V} (h : box x = box y) : x = y :=
  congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h).2) (⟨(),Finset.mem_univ _⟩ : One)

private theorem box_new (V : Type) (x : One → V) : box (x ⟨(),Finset.mem_univ _⟩) = pack x := by
  apply congrArg (@pack (One → V))
  funext i
  rw [Subsingleton.elim i (⟨(),Finset.mem_univ _⟩ : One)]

private theorem seedMove {R J : Type} [CommRing R] {i j : J} {l m : IndexLabel}
    {x : (vectorMinus R (CycleProduct.unitLabels l) (Finset.univ : Finset Unit)).X 0}
    {y : (vectorMinus R (CycleProduct.unitLabels m) (Finset.univ : Finset Unit)).X 0}
    (hi : i = j) (hl : l = m) (hx : HEq x y) :
    Seed.ofVector R i l x = Seed.ofVector R j m y := by
  subst j m
  rw [eq_of_heq hx]

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)
local notation "Tr" => FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)
local notation "Dg" => (FA.ResolutionPullback.diagram E c.toSemiMap.toHom)

def frame (T : Tr) (u : (Dg).X.Strata T) :
    Frame R (implicitAtlasIndex (Dg).toFlowCategoryDiagram c.subAtlas.index T)
      (obsSpace (c.subAtlas.atlas T u).atlas.lab)
      (cornerIndex (Dg).toFlowCategoryDiagram c.subAtlas.index T u) where
  atom i := Seed.ofVector R (chainIdx (Dg).toFlowCategoryDiagram c.subAtlas.index i)
    (labelAt (c.subAtlas.atlas T u).atlas.lab i) (c.geom.seedAt T u i)
  read x i := box (x ⟨i,Finset.mem_univ _⟩)

theorem read_inj (T : Tr) (u : (Dg).X.Strata T) : Function.Injective (frame c T u).read := by
  intro x y h
  funext i
  exact box_inj (congrFun h i.val)

abbrev fs {T X : Tr} (d : FaceDatum T X) (u : (Dg).X.Strata X) :=
  faceObsStep c.geom d u (c.Y.mf X) (c.Y.mf T)
    (faceMorAt c.Y c.faceMor (fun t k a b => (c.faceMor_spec t k a b).1) d).1
    (faceMorAt c.Y c.faceMor (fun t k a b => (c.faceMor_spec t k a b).1) d).2

abbrev ps {T X Y : Tr} (d : ProdDatum T X Y) (u : (Dg).X.Strata X) (v : (Dg).X.Strata Y) :=
  prodObsStep (c.productInput d) u v (c.Y.mf T)

theorem trackF {T X : Tr} (d : FaceDatum T X) (u : (Dg).X.Strata X) :
    Tracks (frame c X u) (frame c T (faceStratum (Dg).X d u)) (faceIdx c.subAtlas.index d u)
      (fs c d u) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, _, extraParts _ (faceIdx_injective c.geom d u), fun _ => rfl, ?_⟩
  · intro i
    refine seedMove ?_ (FaceObs.face_label c.geom d u i) (FaceObs.face_seed c.geom d u i)
    exact Sigma.ext (Subtype.ext (i.1.1.triple_ofFace d)) (cast_heq _ _)
  · intro x v i
    exact box_heq (FaceObs.faceCoords_old c.geom d u x
      (newCLE (c.subAtlas.atlas T (faceStratum (Dg).X d u)).atlas.lab v) i)
  · intro x v i
    have h := FaceObs.faceCoords_new c.geom d u x
      (newCLE (c.subAtlas.atlas T (faceStratum (Dg).X d u)).atlas.lab v) i.val i.2
    exact (congrArg box h).trans (box_new _ (v i))

private theorem prodOld {T X Y : Tr} (d : ProdDatum T X Y)
    (u : (Dg).X.Strata X) (v : (Dg).X.Strata Y)
    (x : (obsSpace (c.subAtlas.atlas X u).atlas.lab).V ×
      (obsSpace (c.subAtlas.atlas Y v).atlas.lab).V)
    (w : (j : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d u v))) →
      ((ps c d u v).seed j).obs.V)
    (i : cornerIndex (Dg).toFlowCategoryDiagram c.subAtlas.index X u ⊕
      cornerIndex (Dg).toFlowCategoryDiagram c.subAtlas.index Y v) :
    HEq ((ps c d u v).obsEquiv (x,w) ⟨FA.prodIdx c.subAtlas.index d u v i,Finset.mem_univ _⟩)
      (obsE ((c.productInput d).exterior (le_refl u) (le_refl v)).isProduct.lab x
        ⟨i,Finset.mem_univ _⟩) := by
  let pin := c.productInput d
  let r := FA.prodIdx c.subAtlas.index d u v
  let L := (c.subAtlas.atlas T (prodStratum (Dg).X d u v)).atlas.lab
  let y := obsE (pin.exterior (le_refl u) (le_refl v)).isProduct.lab x
  let φ := (pin.ident (le_refl u) (le_refl v)).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp)
  have e := Adjoin.vec_in (Set.range r) L (obsEq φ y) (newCLE L w)
    ⟨r i, Finset.mem_univ _⟩ ⟨i,rfl⟩
  have h : (⟨⟨r i,⟨i,rfl⟩⟩,Finset.mem_univ _⟩ :
      ↥(Finset.univ : Finset (Set.range r))) = φ.idx ⟨i,Finset.mem_univ _⟩ :=
    Subtype.ext (Subtype.ext (pin.ident_idx (le_refl u) (le_refl v) i).symm)
  have hh : HEq (obsEq φ y ⟨⟨r i,⟨i,rfl⟩⟩,Finset.mem_univ _⟩)
      (obsEq φ y (φ.idx ⟨i,Finset.mem_univ _⟩)) := by rw [h]
  exact (heq_of_eq e).trans (hh.trans ((heq_of_eq (obsEq_apply φ y _)).trans
    (pin.ident_obs (le_refl u) (le_refl v) i _)))

theorem trackP {T X Y : Tr} (d : ProdDatum T X Y) (u : (Dg).X.Strata X) (v : (Dg).X.Strata Y) :
    Tracks (N := NewIdx (Set.range (FA.prodIdx c.subAtlas.index d u v))) (Y := c.Y.mf T) (Y' := c.Y.mf T)
      ((frame c X u).pair (frame c Y v)) (frame c T (prodStratum (Dg).X d u v))
      (FA.prodIdx c.subAtlas.index d u v) (ps c d u v) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, _, extraParts _
    (CellSteps.prodIdx_injective (c.productInput d) (le_refl u) (le_refl v)), fun _ => rfl, ?_⟩
  · rintro (i|i)
    · have h := ProdNatural.leftSeeds c.geom d u v
      refine seedMove ?_ (h.2.1 i) (h.2.2 i)
      exact Sigma.ext (Subtype.ext (i.1.1.triple_ofLeft d)) (cast_heq _ _)
    · have h := ProdNatural.rightSeeds c.geom d u v
      refine seedMove ?_ (h.2.1 i) (h.2.2 i)
      exact Sigma.ext (Subtype.ext (i.1.1.triple_ofRight d)) (cast_heq _ _)
  · rintro x w (i|i)
    · exact box_heq ((prodOld c d u v x w (.inl i)).trans
        ((isProductObsEquiv_obsE ((c.productInput d).exterior (le_refl u) (le_refl v)).isProduct.lab).1 x i))
    · exact box_heq ((prodOld c d u v x w (.inr i)).trans
        ((isProductObsEquiv_obsE ((c.productInput d).exterior (le_refl u) (le_refl v)).isProduct.lab).2 x i))
  · intro x w i
    let φ := ((c.productInput d).ident (le_refl u) (le_refl v)).toLabelIso.fin Finset.univ Finset.univ
      (fun _ => by simp)
    let L := (c.subAtlas.atlas T (prodStratum (Dg).X d u v)).atlas.lab
    let y := obsE ((c.productInput d).exterior (le_refl u) (le_refl v)).isProduct.lab x
    have h := Adjoin.vec_out (Set.range (FA.prodIdx c.subAtlas.index d u v)) L (obsEq φ y)
      (newCLE L w) ⟨i.val, Finset.mem_univ _⟩ ((FaceObs.mem_compl_up _ _).1 i.2)
    exact (congrArg box h).trans (box_new _ (w i))

end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end
