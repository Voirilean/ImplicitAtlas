import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Tot
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdMatchR
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdFormal
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdSigns
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdHEq

/-! Pardon, arXiv:1309.2370v6, §7.3: a face map on the right factor commutes with the product map of
an augmented resolution cell, up to the orientation sign of the dimension of the left factor. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-- The relative isomorphisms of a face step on the right factor of a product step cancel. -/
theorem prodR_obj_heq {R : Type} [CommRing R] {K : Type} (B1 B2 : K → HA.ComplexOf R)
    (iso : ∀ k, B1 k ≅ B2 k)
    {A cA B cB B' cB' C cC : HA.ComplexOf R}
    (iA : A ≅ cA) (iB : B ≅ cB) (iB' : B' ≅ cB') (iC : C ≅ cC)
    (F1 : HA.tensorCx cA cB ⟶ cC) (G : cB ⟶ cB') {k k' : K} (hk : k = k') (F2 : cC ⟶ B2 k)
    (H : HA.tensorCx cA cB' ⟶ B2 k') (r : R)
    (hfg : HEq (HA.tensorMap (𝟙 cA) G ≫ H) (r • (F1 ≫ F2))) :
    HEq (r • ((HA.tensorMap iA.hom iB.hom ≫ F1 ≫ iC.inv) ≫ (iC.hom ≫ F2 ≫ (iso k).inv)))
      (HA.tensorMap (𝟙 A) (iB.hom ≫ G ≫ iB'.inv) ≫
        (HA.tensorMap iA.hom iB'.hom ≫ H ≫ (iso k').inv)) := by
  subst hk
  have e : HA.tensorMap (𝟙 cA) G ≫ H = r • (F1 ≫ F2) := eq_of_heq hfg
  refine heq_of_eq ?_
  have t : HA.tensorMap (𝟙 A) (iB.hom ≫ G ≫ iB'.inv) ≫ HA.tensorMap iA.hom iB'.hom =
      HA.tensorMap iA.hom iB.hom ≫ HA.tensorMap (𝟙 cA) G := by
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  rw [← Category.assoc (HA.tensorMap (𝟙 A) (iB.hom ≫ G ≫ iB'.inv)), t]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (HA.tensorMap (𝟙 cA) G), e, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- `relProdSign_faceRight` with the face data given by equations, so that no rewriting takes
place inside types depending on them. -/
theorem relProdSign_faceRight' (R : Type) [CommRing R] {d e e' : ℤ} {mX mY mY' q k : ℕ}
    {V c c' : ℤ} (he : e = e') (hm : mY = mY' + k) (hc : c = c' + 1) :
    relProdSign R d e mX mY (q + k) V c =
      HA.shiftSign R V * relProdSign R d e' mX mY' q V c' := by
  subst he hm hc
  exact relProdSign_faceRight R d e mX mY' q k V c'

theorem totR : TotR c := by
  intro T X Y Y' T' d e d' e' h₁ h₂ x x' y y' h k
  rw [tF_eq, tF_eq]
  unfold tP MFAtlasProdStep.total
  refine prodR_abstract
    (G := fun i : {p : (Dg c).X.Strata T × (Dg c).X.Strata T // p.1 ≤ p.2} =>
      (c.localModel T i.1.1 i.1.2 i.2).relDiag)
    (i := ⟨(_, _), faceStratum_mono (Dg c).X e' (prodStratum_mono (Dg c).X d' h k)⟩)
    (i' := ⟨(_, _), prodStratum_mono (Dg c).X d h (faceStratum_mono (Dg c).X e k)⟩)
    (Subtype.ext (Prod.ext (pr_stratum c d e d' e' h₁ h₂ x y).symm
      (pr_stratum c d e d' e' h₁ h₂ x' y').symm))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun p => pr_finset c d e d' e' h₁ h₂ x x' h y y' k p.1 p.2) (fun a b hab => ?_)
  refine (heq_of_eq (congrArg (fun z => HA.shiftSign R X.vdim • z)
      (congrArg₂ (fun u v => u ≫ v) ((c.relProdStep d' x x' h y y' k).obj_eq a b hab)
        (faceHomD_app c e' (FA.prodStratum (Dg c).X d' x y) (FA.prodStratum (Dg c).X d' x' y')
          (prodStratum_mono (Dg c).X d' h k)
          ((VA.productIndex a.1 a.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
            CellSteps.prodIdx_injective (c.productInput d') h k⟩)
          ((VA.productIndex b.1 b.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
            CellSteps.prodIdx_injective (c.productInput d') h k⟩)
          (Finset.map_subset_map.mpr (VA.productIndex_mono hab.1 hab.2)))))).trans
    (HEq.trans ?_ (heq_of_eq (congrArg₂ (fun u v => u ≫ v)
      (congrArg (fun z => HA.tensorMap (𝟙 ((c.localModel X x x' h).relDiag.obj a.1 b.1 hab.1)) z)
        (faceHomD_app c e y y' k a.2 b.2 hab.2))
      ((c.relProdStep d x x' h (FA.faceStratum (W := (Dg c).X) e y)
        (FA.faceStratum (W := (Dg c).X) e y') (faceStratum_mono (Dg c).X e k)).obj_eq
        (a.1, a.2.map (jj c e y')) (b.1, b.2.map (jj c e y'))
        ⟨hab.1, Finset.map_subset_map.mpr hab.2⟩))).symm)
  have hk : (⟨FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x y),
        FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y'),
        faceStratum_mono (Dg c).X e' (prodStratum_mono (Dg c).X d' h k),
        ((VA.productIndex a.1 a.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
          CellSteps.prodIdx_injective (c.productInput d') h k⟩).map
          (jj c e' (FA.prodStratum (Dg c).X d' x' y')),
        ((VA.productIndex b.1 b.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
          CellSteps.prodIdx_injective (c.productInput d') h k⟩).map
          (jj c e' (FA.prodStratum (Dg c).X d' x' y')),
        Finset.map_subset_map.mpr (Finset.map_subset_map.mpr
          (VA.productIndex_mono hab.1 hab.2))⟩ : TermIdx c T) =
      ⟨FA.prodStratum (Dg c).X d x (FA.faceStratum (W := (Dg c).X) e y),
        FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y'),
        prodStratum_mono (Dg c).X d h (faceStratum_mono (Dg c).X e k),
        (VA.productIndex a.1 (a.2.map (jj c e y'))).map
          ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'),
            CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k)⟩,
        (VA.productIndex b.1 (b.2.map (jj c e y'))).map
          ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'),
            CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k)⟩,
        Finset.map_subset_map.mpr (VA.productIndex_mono
          hab.1 (Finset.map_subset_map.mpr hab.2))⟩ :=
    TermIdx.ext_heq c _ _ (pr_stratum c d e d' e' h₁ h₂ x y).symm
      (pr_stratum c d e d' e' h₁ h₂ x' y').symm
      (pr_finset c d e d' e' h₁ h₂ x x' h y y' k a.1 a.2)
      (pr_finset c d e d' e' h₁ h₂ x x' h y y' k b.1 b.2)
  refine prodR_obj_heq
    (fun t : TermIdx c T => (c.localModel T t.S t.Q t.le).relDiag.obj t.I t.J t.sub)
    (fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).relCx)
    (fun t => (c.localModel T t.S t.Q t.le).relIso t.I t.J t.sub)
    _ _ _ _ _ _ hk _ _ _ ?_
  refine prodR_chain_heq (K := TermIdx c T)
    (κf := kap c e y y' k a.2 b.2 hab.2)
    (κp := kapP c d' x x' h y y' k a.1 b.1 a.2 b.2 hab.1 hab.2)
    (κp' := kapP c d x x' h (FA.faceStratum (W := (Dg c).X) e y)
      (FA.faceStratum (W := (Dg c).X) e y') (faceStratum_mono (Dg c).X e k)
      a.1 b.1 (a.2.map (jj c e y')) (b.2.map (jj c e y'))
      hab.1 (Finset.map_subset_map.mpr hab.2))
    (κf' := kap c e' (FA.prodStratum (Dg c).X d' x y) (FA.prodStratum (Dg c).X d' x' y')
      (prodStratum_mono (Dg c).X d' h k)
      ((VA.productIndex a.1 a.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
        CellSteps.prodIdx_injective (c.productInput d') h k⟩)
      ((VA.productIndex b.1 b.2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
        CellSteps.prodIdx_injective (c.productInput d') h k⟩)
      (Finset.map_subset_map.mpr (VA.productIndex_mono hab.1 hab.2)))
    (ι4 := fun t => FA.cornerIndex (Dg c) c.subAtlas.index T t.Q)
    (LB4 := fun t => (closedA c.geom T t.le).lab)
    (V4 := fun t => ↥(VA.deform (closedA c.geom T t.le) t.I t.J))
    (U4 := fun t => (VA.supp (closedA c.geom T t.le) t.I t.J (VA.fullSupport _))ᶜ)
    (N4 := fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).rel)
    (act4 := fun t => ((c.localModel T t.S t.Q t.le).term t.I t.J).act)
    (col4 := fun t => (c.subAtlas.atlas T t.Q).baseStrata.dim ⟨t.S, t.le⟩ +
      (GA.dimE (closedA c.geom T t.le).lab Finset.univ : ℤ))
    (P' := fun _ => NewIdx (Set.range
      (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'))))
    (Nf' := fun _ => NewIdx (Set.range
      (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))))
    (mu c e').2 hk _ _ _ _ (mor_prod_face_right c d e d' e' h₁ h₂)
    (prSigma c d e d' e' h₁ h₂ x' y')
    (pr_hmatching c d e d' e' h₁ h₂ x x' h y y' k a.1 b.1 hab.1 a.2 b.2 hab.2) _ (fun q => ?_)
  have hd : (c.subAtlas.atlas Y (FA.faceStratum (W := (Dg c).X) e y')).baseStrata.dim
        ⟨FA.faceStratum (W := (Dg c).X) e y, faceStratum_mono (Dg c).X e k⟩ =
      (c.subAtlas.atlas Y' y').baseStrata.dim ⟨y, k⟩ := by
    rw [atlas_dim, atlas_dim, FA.AugmentedFlow.codim_faceStratum, vdim_face e]
    push_cast; ring
  have hm : GA.dimE (c.subAtlas.atlas Y (FA.faceStratum (W := (Dg c).X) e y')).atlas.lab
        Finset.univ =
      GA.dimE (c.subAtlas.atlas Y' y').atlas.lab Finset.univ +
        (kap c e y y' k a.2 b.2 hab.2).degree :=
    stepData_dim (kap c e y y' k a.2 b.2 hab.2)
  have hcy : ((FA.faceStratum (W := (Dg c).X) e y).codim : ℤ) = (y.codim : ℤ) + 1 := by
    rw [codim_faceStratum]; push_cast; ring
  exact relProdSign_faceRight' R hd hm hcy

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
