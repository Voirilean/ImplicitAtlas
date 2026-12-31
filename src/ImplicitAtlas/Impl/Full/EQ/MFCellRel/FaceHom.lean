import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceAux

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.7): a face step on the relative homotopy colimits of a
stratum pair as a total map followed by a reindexing; the composite of two face morphisms of
MF-sets; the chain index of a face of an atomic index. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The chain index of a face of an atomic index -/

theorem chainFace_chainIdx {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}
    {D : FA.FlowCategoryDiagram Z P} (Ab : FA.CornerAtlas D) {T X : FA.FlowTriple P}
    (d : FA.FaceDatum T X) {u : D.X.Strata X} (w : FA.cornerIndex D Ab.index X u) :
    chainFaceIdx D Ab.index d (chainIdx D Ab.index w) =
      chainIdx D Ab.index (FA.faceIdx Ab.index d u w) := by
  have key : ∀ (t t' : FA.FlowTriple P) (h : t = t') (x : Ab.index t)
      (hx : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t)
      (hx' : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t'),
      (⟨⟨t, hx⟩, x⟩ : implicitAtlasIndex D Ab.index T) =
        ⟨⟨t', hx'⟩, cast (congrArg Ab.index h) x⟩ := by
    intro t t' h x hx hx'
    subst h
    rfl
  exact key _ _ (w.1.1.triple_ofFace d).symm w.2 _ _

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

section FaceHom
variable {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}

/-- The morphism of MF-sets of a face, used by every face step. -/
def mu (d : FA.FaceDatum T X) :
    {φ : (c.Y.mf X).toFaceIndex.Hom (c.Y.mf T).toFaceIndex // φ.Valid} :=
  faceMorAt c.Y c.faceMor (fun t k h0 hn => (c.faceMor_spec t k h0 hn).1) d

theorem mu_point (d : FA.FaceDatum T X) (j) (x) :
    c.Y.point T (c.Y.toFModuleData.faceMap d ((c.Y.point X).symm ⟨j, x⟩)) =
      ⟨(mu c d).1.toFun j, (mu c d).1.cellMap j x⟩ := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact (c.faceMor_spec T k h0 hn).2 j x

/-- The diagram morphism of a face step with its zero shift removed. -/
def faceHomD (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u) :
    HA.DiagramHom (c.localModel X s u h).relDiag
      (comapDiagram (fun U => U.map ⟨FA.faceIdx c.subAtlas.index d u,
          faceIdx_injective c.geom d u⟩)
        (c.relFaceStep d s u h).hmono
        (c.localModel T (FA.faceStratum (W := (Dg c).X) d s)
          (FA.faceStratum (W := (Dg c).X) d u) (faceStratum_mono (Dg c).X d h)).relDiag) :=
  ((c.relFaceStep d s u h).homRel _ _ _).comp
    (comapHom _ (c.relFaceStep d s u h).hmono (zeroDiag _))

theorem tF_eq (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u) :
    tF c d s u h =
      HA.totalMap (G := comapDiagram _ (c.relFaceStep d s u h).hmono
          (c.localModel T (FA.faceStratum (W := (Dg c).X) d s)
            (FA.faceStratum (W := (Dg c).X) d u) (faceStratum_mono (Dg c).X d h)).relDiag)
          (faceHomD c d s u h) ≫
        reindexTotal _ (c.relFaceStep d s u h).hmono
          (c.localModel T (FA.faceStratum (W := (Dg c).X) d s)
            (FA.faceStratum (W := (Dg c).X) d u) (faceStratum_mono (Dg c).X d h)).relDiag := by
  unfold tF MFAtlasStep.totalRel
  exact totalRel_zero _ _ _

theorem faceHomD_app (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u)
    (U V : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X u)) (hUV : U ≤ V) :
    (faceHomD c d s u h).app U V hUV =
      ((c.localModel X s u h).relIso U V hUV).hom ≫
        ((((c.relFaceStep d s u h).termRel U V hUV).comp) ≫ (shiftCxZeroIso _).hom) ≫
        ((c.localModel T (FA.faceStratum (W := (Dg c).X) d s)
          (FA.faceStratum (W := (Dg c).X) d u) (faceStratum_mono (Dg c).X d h)).relIso
            (U.map ⟨FA.faceIdx c.subAtlas.index d u, faceIdx_injective c.geom d u⟩)
            (V.map ⟨FA.faceIdx c.subAtlas.index d u, faceIdx_injective c.geom d u⟩)
            (Finset.map_subset_map.mpr hUV)).inv := by
  change (c.relFaceStep d s u h).objRel U V hUV ≫ (shiftCxZeroIso _).hom = _
  rw [(c.relFaceStep d s u h).objRel_eq]
  simp only [Category.assoc]
  erw [shiftMap_zeroIso]
  rfl

end FaceHom

/-! ### Two face steps commute: the morphisms of MF-sets -/

theorem faceHom_comp
    {T X Y V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y) (p : FA.FaceDatum X V) (q : FA.FaceDatum Y V)
    (h₁ : a.k.val < b.k.val) (h₂ : p.k.val = b.k.val - 1) (h₃ : q.k.val = a.k.val) :
    (mu c a).1.comp (mu c p).1 = (mu c b).1.comp (mu c q).1 := by
  have key : ∀ j x,
      (⟨(mu c a).1.toFun ((mu c p).1.toFun j),
          (mu c a).1.cellMap _ ((mu c p).1.cellMap j x)⟩ : Σ j, (c.Y.mf T).toFaceIndex.cell j) =
        ⟨(mu c b).1.toFun ((mu c q).1.toFun j),
          (mu c b).1.cellMap _ ((mu c q).1.cellMap j x)⟩ := by
    intro j x
    have ep : (c.Y.point X).symm ⟨(mu c p).1.toFun j, (mu c p).1.cellMap j x⟩ =
        c.Y.toFModuleData.faceMap p ((c.Y.point V).symm ⟨j, x⟩) := by
      rw [← mu_point c p, Homeomorph.symm_apply_apply]
    have eq' : (c.Y.point Y).symm ⟨(mu c q).1.toFun j, (mu c q).1.cellMap j x⟩ =
        c.Y.toFModuleData.faceMap q ((c.Y.point V).symm ⟨j, x⟩) := by
      rw [← mu_point c q, Homeomorph.symm_apply_apply]
    rw [← mu_point c a, ← mu_point c b, ep, eq']
    exact congrArg (c.Y.point T)
      (congrArg (fun f => f ((c.Y.point V).symm ⟨j, x⟩))
        (c.Y.toFModule.face_face a b p q h₁ h₂ h₃))
  have hcell : ∀ j : c.Y.Idx V, Nonempty ((c.Y.mf V).toFaceIndex.cell j) := by
    intro j
    obtain ⟨x, _⟩ := ((c.Y.mf V).valid.1 j).strat_surjective
      ((c.Y.mf V).toFaceIndex.obj j).top
    exact ⟨x⟩
  refine FaceIndex.Hom.ext_of_cellMap (c.Y.mf V).valid
    (valid_comp (mu c a).2 (mu c p).2) (valid_comp (mu c b).2 (mu c q).2)
    (funext fun j => ?_) (fun j x => ?_)
  · obtain ⟨x⟩ := hcell j
    exact (Sigma.mk.inj_iff.1 (key j x)).1
  · exact (Sigma.mk.inj_iff.1 (key j x)).2

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
