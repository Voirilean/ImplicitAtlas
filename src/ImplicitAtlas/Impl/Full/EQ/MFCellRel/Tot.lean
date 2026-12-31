import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceFace
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Reduce

/-! Pardon, arXiv:1309.2370v6, §7.3: the two factorizations of a codimension two face give the
same map of relative homotopy colimits (`TotFF`). -/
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

attribute [local instance] IndexLabel.group IndexLabel.finiteGroup IndexLabel.normed
  IndexLabel.normedSpace

/-- The middle chart identification cancels in the composite of two step maps. -/
theorem cancel_middle {C : Type*} [Category C] {x y z cV cX cT sX sT : C} (iV : x ≅ cV)
    (iX : y ≅ cX) (iT : z ≅ cT) (f : cV ⟶ sX) (z1 : sX ⟶ cX) (g : cX ⟶ sT) (z2 : sT ⟶ cT) :
    (iV.hom ≫ (f ≫ z1) ≫ iX.inv) ≫ (iX.hom ≫ (g ≫ z2) ≫ iT.inv) =
      iV.hom ≫ ((f ≫ z1 ≫ g) ≫ z2) ≫ iT.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

section Two
variable {T X V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (a : FA.FaceDatum T X) (p : FA.FaceDatum X V) (s t : (Dg c).X.Strata V) (h : s ≤ t)
  (U W : Finset (FA.cornerIndex (Dg c) c.subAtlas.index V t)) (hUW : U ≤ W)

/-- The chain map of the composite of the two face steps `p` and then `a`. -/
noncomputable abbrev fpa :=
  compStep ((c.relFaceStep p s t h).termRel U W hUW)
    ((c.relFaceStep a _ _ (faceStratum_mono (Dg c).X p h)).termRel (U.map (jj c p t))
      (W.map (jj c p t)) (Finset.map_subset_map.mpr hUW))

theorem faceHomD_comp_app :
    (faceHomD c p s t h).app U W hUW ≫
        (faceHomD c a _ _ (faceStratum_mono (Dg c).X p h)).app (U.map (jj c p t))
          (W.map (jj c p t)) (Finset.map_subset_map.mpr hUW) =
      ((c.localModel V s t h).relIso U W hUW).hom ≫
        ((fpa c a p s t h U W hUW).comp ≫ (shiftCxZeroIso _).hom) ≫
        ((c.localModel T _ _
            (faceStratum_mono (Dg c).X a (faceStratum_mono (Dg c).X p h))).relIso
          ((U.map (jj c p t)).map (jj c a _)) ((W.map (jj c p t)).map (jj c a _))
          (Finset.map_subset_map.mpr (Finset.map_subset_map.mpr hUW))).inv :=
  (congrArg₂ (fun x y => x ≫ y) (faceHomD_app c p s t h U W hUW)
    (faceHomD_app c a _ _ (faceStratum_mono (Dg c).X p h) (U.map (jj c p t))
      (W.map (jj c p t)) (Finset.map_subset_map.mpr hUW))).trans
    (cancel_middle _ _ _ _ _ _ _)

end Two

theorem totFF : TotFF c := by
  intro T X Y V a b p q h₁ h₂ h₃ s t h
  refine (heq_of_eq ((congrArg₂ (fun x y => x ≫ y) (tF_eq c p s t h)
      (tF_eq c a _ _ (faceStratum_mono (Dg c).X p h))).trans
    (ActObs.totalMap_reindex_comp _ (c.relFaceStep p s t h).hmono _
      (c.relFaceStep a _ _ (faceStratum_mono (Dg c).X p h)).hmono _ _))).trans
    (HEq.trans ?_ (heq_of_eq ((congrArg₂ (fun x y => x ≫ y) (tF_eq c q s t h)
      (tF_eq c b _ _ (faceStratum_mono (Dg c).X q h))).trans
    (ActObs.totalMap_reindex_comp _ (c.relFaceStep q s t h).hmono _
      (c.relFaceStep b _ _ (faceStratum_mono (Dg c).X q h)).hmono _ _))).symm)
  refine ActObs.totalMap_reindex_congr
    (G := fun i : {x : (Dg c).X.Strata T × (Dg c).X.Strata T // x.1 ≤ x.2} =>
      (c.localModel T i.1.1 i.1.2 i.2).relDiag)
    (i := ⟨(_, _), faceStratum_mono (Dg c).X a (faceStratum_mono (Dg c).X p h)⟩)
    (i' := ⟨(_, _), faceStratum_mono (Dg c).X b (faceStratum_mono (Dg c).X q h)⟩)
    (Subtype.ext (Prod.ext (ff_stratum c a b p q h₁ h₂ h₃ s)
      (ff_stratum c a b p q h₁ h₂ h₃ t))) _ _ _ _
    (fun v => finset_map_map_heq (jj c p t) (jj c a _) (jj c q t) (jj c b _)
      (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (ff_stratum c a b p q h₁ h₂ h₃ t))
      (ff_idx c a b p q h₁ h₂ h₃ t) v) _ _ (fun U W hUW => ?_)
  refine (heq_of_eq (faceHomD_comp_app c a p s t h U W hUW)).trans
    (HEq.trans ?_ (heq_of_eq (faceHomD_comp_app c b q s t h U W hUW)).symm)
  have hk : (⟨_, _, faceStratum_mono (Dg c).X a (faceStratum_mono (Dg c).X p h),
        (U.map (jj c p t)).map (jj c a _), (W.map (jj c p t)).map (jj c a _),
        Finset.map_subset_map.mpr (Finset.map_subset_map.mpr hUW)⟩ : TermIdx c T) =
      ⟨_, _, faceStratum_mono (Dg c).X b (faceStratum_mono (Dg c).X q h),
        (U.map (jj c q t)).map (jj c b _), (W.map (jj c q t)).map (jj c b _),
        Finset.map_subset_map.mpr (Finset.map_subset_map.mpr hUW)⟩ :=
    TermIdx.ext_heq c _ _ (ff_stratum c a b p q h₁ h₂ h₃ s) (ff_stratum c a b p q h₁ h₂ h₃ t)
      (finset_map_map_heq (jj c p t) (jj c a _) (jj c q t) (jj c b _)
        (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (ff_stratum c a b p q h₁ h₂ h₃ t))
        (ff_idx c a b p q h₁ h₂ h₃ t) U)
      (finset_map_map_heq (jj c p t) (jj c a _) (jj c q t) (jj c b _)
        (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (ff_stratum c a b p q h₁ h₂ h₃ t))
        (ff_idx c a b p q h₁ h₂ h₃ t) W)
  refine heq_conj (fun k : TermIdx c T => (c.localModel T k.S k.Q k.le).relDiag.obj k.I k.J k.sub)
    (fun k => ((c.localModel T k.S k.Q k.le).term k.I k.J).relCx)
    (fun k => (c.localModel T k.S k.Q k.le).relIso k.I k.J k.sub) _ hk _ _ ?_
  refine heq_post (fun k : TermIdx c T =>
      FA.AugmentedFlow.shiftCx 0 ((c.localModel T k.S k.Q k.le).term k.I k.J).relCx)
    (fun k => ((c.localModel T k.S k.Q k.le).term k.I k.J).relCx)
    (fun k => (shiftCxZeroIso ((c.localModel T k.S k.Q k.le).term k.I k.J).relCx).hom) hk _ _ ?_
  exact comp_heq_of_hmatching
    (fun k : TermIdx c T => ↥(VA.deform (closedA c.geom T k.le) k.I k.J))
    (fun k => (VA.supp (closedA c.geom T k.le) k.I k.J (VA.fullSupport _))ᶜ)
    (fun k => FA.cornerIndex (Dg c) c.subAtlas.index T k.Q)
    (fun k => (closedA c.geom T k.le).lab)
    (fun k => ((c.localModel T k.S k.Q k.le).term k.I k.J).rel)
    (fun k => ((c.localModel T k.S k.Q k.le).term k.I k.J).act)
    (fun k => (c.subAtlas.atlas T k.Q).baseStrata.dim ⟨k.S, k.le⟩ +
      (GA.dimE (closedA c.geom T k.le).lab Finset.univ : ℤ))
    hk (ffSigma c a b p q h₁ h₂ h₃ t) (ff_hmatching c a b p q h₁ h₂ h₃ s t h U W hUW)
    (fpa c a p s t h U W hUW) (fpa c b q s t h U W hUW)

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
