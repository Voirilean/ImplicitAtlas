import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Pinned
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces

/-!
The face isomorphisms of the pulled back data are pinned by the face chart maps of `f*A`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi mapsTo_homeo)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

theorem pinned_face (hP : c.Pinned A.identification)
    (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h' : (diagram E f).X.Supp (t.omit k h0 hn))
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h'))
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f)
      (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')))
    (y : (Atlas.chartAtlas A f (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h')).atlas.Regular I)
    (foot : GA.Foot (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.transitions ∅ I y.val
      ((Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.base x))
    (fm : C((Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.Regular I,
      (Atlas.chartAtlas A f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram)
        t k h0 hn h')).atlas.Regular
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
          ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h')))))
    (fminj : Function.Injective fm)
    (fmc : ∀ y', (fm y').val = Atlas.faceChart A f ⟨k, h0, hn, rfl⟩
      (FModule.Strata.top (diagram E f).X _ h') I y'.val)
    (foot₂ : GA.Foot (Atlas.chartAtlas A f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram)
        t k h0 hn h')).atlas.transitions ∅
      (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))) (fm y).val
      ((Atlas.chartAtlas A f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram)
        t k h0 hn h')).atlas.base
        ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
          omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩))
    (φ : C(GA.E (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.lab I,
      GA.E (Atlas.chartAtlas A f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram)
        t k h0 hn h')).atlas.lab
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
          ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h')))))
    (hφ : ObsMatches (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.lab
      (Atlas.chartAtlas A f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram)
        t k h0 hn h')).atlas.lab
      (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h')) I φ)
    (v : ↥((pO c f (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')).fiber x))
    (w : ↥(GA.ObsLine (Atlas.chartAtlas A f (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h')).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (Atlas.chartAtlas A f t
      (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
      (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))) ℤ))
    (hw : PushesTo φ 0 0
      (n := GA.dimE (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.lab I)
      (m := GA.dimE (Atlas.chartAtlas A f t
        (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
          ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h')))) w w') :
    GermPush fm y
      ((orientationCore c f).isOrientation (t.omit k h0 hn) _ I x y foot v w)
      ((orientationCore c f).isOrientation t
        (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h') _
        ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
          omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩ (fm y)
        foot₂ ((orientationCore c f).faceIso t k h0 hn h' x v) w') := by
  let D1 := datum c f (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')
    ((t.along f).omit k h0 hn) (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))
    (FlowTriple.along_omit f t k h0 hn) (kappa_omit f t k h0 hn h')
  let D2 := datum c f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')
    (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
      (suppOmit f t k h0 hn h')) rfl (heq_of_eq (kappa_omittedFace f t k h0 hn h'))
  have hg1 : D1.g x = ptOmit f t k h0 hn h' x :=
    Subtype.ext (eq_of_heq ((D1.g_val x).symm.trans (ptOmit_heq f t k h0 hn h' x)))
  have hfp : D2.g ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
        omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩ =
      ⟨facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn (D1.g x).val,
        omittedFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
          (suppOmit f t k h0 hn h') (D1.g x)⟩ := by
    refine Subtype.ext (eq_of_heq ((D2.g_val _).symm.trans (heq_of_eq ?_)))
    change facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val =
      facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn (D1.g x).val
    rw [hg1]
    exact facePoint_along f t k h0 hn x.val
  have hidx : ∀ a, faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h')) (D1.r a) =
      D2.r (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h') a) := fun a =>
    face_idx (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
      (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
      (FlowTriple.along_omit f t k h0 hn) rfl D1 D2 a
  have hJ : (I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))) =
      (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
        ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))).image D2.r := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => hidx a
  let L1 := LineIso.ofRestriction D1.hr D1.hd I (I.image D1.r) rfl
  let L2 := LineIso.ofRestriction D2.hr D2.hd _ _ hJ
  have hm1 : ∀ a, a ∈ I ↔ D1.r a ∈ I.image D1.r := TransportOrient.memI I
  have hm2 : ∀ a, a ∈ I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h')) ↔
      D2.r a ∈ (I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))) := by
    intro a
    rw [hJ]
    exact TransportOrient.memI _ a
  let fE : C((A.atlas ((t.along f).omit k h0 hn)
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))).atlas.Regular (I.image D1.r),
      (A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h'))).atlas.Regular
        ((I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
          (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
          (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))))) :=
    ⟨fun z => L2.chi (fm (L1.chi.symm z)),
      L2.chi.continuous.comp (fm.continuous.comp L1.chi.symm.continuous)⟩
  have sq : ∀ z, fE (L1.chi z) = L2.chi (fm z) := fun z => by
    change L2.chi (fm (L1.chi.symm (L1.chi z))) = _
    rw [L1.chi.symm_apply_apply]
  have finj : Function.Injective fE := L2.chi.injective.comp (fminj.comp L1.chi.symm.injective)
  have fcompat : ∀ y', (fE y').val = A.identification.face
      (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
      (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h')) (I.image D1.r) y'.val := by
    intro y'
    obtain ⟨z, rfl⟩ := L1.chi.surjective y'
    rw [sq]
    have e1 : (L1.chi z).val = D1.h I z.val :=
      eq_of_heq (LineIso.ofRestriction_chi D1.hr D1.hd I _ rfl z)
    rw [e1]
    refine eq_of_heq ((LineIso.ofRestriction_chi D2.hr D2.hd _ _ hJ (fm z)).trans ?_)
    rw [fmc z]
    exact face_compat (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
      (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
      (FlowTriple.along_omit f t k h0 hn) rfl (kappa_omit f t k h0 hn h') D1 D2 I z.val
  have footE := ofRestriction_foot D1.hr D1.hd I (I.image D1.r) rfl x y foot
  have foot₂E : GA.Foot (A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram)
        (t.along f) k h0 hn (suppOmit f t k h0 hn h'))).atlas.transitions ∅
      ((I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h')))) (fE (L1.chi y)).val
      ((A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h'))).atlas.base
        ⟨facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn (D1.g x).val,
          omittedFace_point_le (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
            (suppOmit f t k h0 hn h') (D1.g x)⟩) := by
    rw [sq, ← hfp]
    exact ofRestriction_foot D2.hr D2.hd _ _ hJ _ (fm y) foot₂
  let p1 := phi D1.hr hm1
  let p2 := phi D2.hr hm2
  let φE : C(GA.E (A.atlas ((t.along f).omit k h0 hn)
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))).atlas.lab (I.image D1.r),
      GA.E (A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h'))).atlas.lab
        ((I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
          (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
          (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))))) :=
    ⟨fun u => p2 (φ (p1.symm u)), p2.continuous.comp (φ.continuous.comp p1.symm.continuous)⟩
  have hφE : ObsMatches (A.atlas ((t.along f).omit k h0 hn)
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))).atlas.lab
      (A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h'))).atlas.lab
      (faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))) (I.image D1.r) φE :=
    obsMatches_transport _ _ _ _ D1.r D2.r
      (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) ⟨k, h0, hn, rfl⟩
        (FModule.Strata.top (diagram E f).X _ h'))
      (faceIdx (D := E.toFlowCategoryDiagram) A.index
        (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))) hidx I φ hφ p1 p2
      (fun w a => phi_heq' D1.hr hm1 w a _) (fun w b hb => phi_heq' D2.hr hm2 w b hb)
      (TransportOrient.phi_zero D1.hr hm1) (TransportOrient.phi_zero D2.hr hm2) φE (fun _ => rfl)
  let vE := D1.fib x v
  let wE := obsEq (R := ℤ) D1.hr hm1 w
  let w'E := obsEq (R := ℤ) D2.hr hm2 w'
  have hface := Atlas.faceChart_isRestriction A f (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
    (FModule.Strata.top (diagram E f).X _ h')
  have hdimE : GA.dimE (Atlas.chartAtlas A f t
        (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
          ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))) =
      GA.dimE (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas.lab I :=
    dimE_image _ _ _ hface.1 hface.2.1 I
  have hpush : PushesTo φE 0 0
      (n := GA.dimE (A.atlas ((t.along f).omit k h0 hn)
        (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))).atlas.lab (I.image D1.r))
      (m := GA.dimE (A.atlas (t.along f) (omittedFace (D := E.toFlowCategoryDiagram) (t.along f)
        k h0 hn (suppOmit f t k h0 hn h'))).atlas.lab
        ((I.image D1.r).image (faceIdx (D := E.toFlowCategoryDiagram) A.index
          (⟨k, h0, hn, rfl⟩ : FaceDatum (t.along f) ((t.along f).omit k h0 hn))
          (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h'))))) wE w'E :=
    pushesTo_forward p1 p2 φ φE (fun u => by
        change p2 (φ (p1.symm (p1 u))) = p2 (φ u)
        rw [p1.symm_apply_apply])
      0 0 0 0 (TransportOrient.phi_zero D1.hr hm1) (TransportOrient.phi_zero D2.hr hm2) hφ.2.1
      (TransportOrient.dim_eq D1.hr hm1).symm (TransportOrient.dim_eq D2.hr hm2).symm hdimE.symm
      w w' wE w'E (TransportOrient.obsEq_heq D1.hr hm1 w) (TransportOrient.obsEq_heq D2.hr hm2 w')
      hw
  have G := hP.face_value (t.along f) k h0 hn (suppOmit f t k h0 hn h') (D1.g x) (I.image D1.r)
    (L1.chi y) footE fE finj fcompat foot₂E φE hφE vE wE w'E hpush
  obtain ⟨hf1, hv1⟩ := D1.line I (I.image D1.r) rfl hm1 x y foot v w
  obtain ⟨hf2, hv2⟩ := D2.line _ _ hJ hm2
    ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
      omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩ (fm y)
    foot₂ ((orientationCore c f).faceIso t k h0 hn h' x v) w'
  have hdeg : GA.regDim (Atlas.chartAtlas A f (t.omit k h0 hn)
        (FModule.Strata.top (diagram E f).X _ h')).atlas I =
      GA.regDim (Atlas.chartAtlas A f t
        (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas
        (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
          ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))) := by
    have h1 := regDim_int (Atlas.chartAtlas A f (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h')).atlas I y
    have h2 := regDim_int (Atlas.chartAtlas A f t
      (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas _ (fm y)
    have h3 : cornerDim (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
          (FModule.Strata.top (diagram E f).X _ h') =
        cornerDim (diagram E f).toFlowCategoryDiagram t
          (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h') := by
      have hv := AugmentedFlow.vdim_face (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
      have hc : (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h').codim =
          (FModule.Strata.top (diagram E f).X _ h').codim + 1 :=
        AugmentedFlow.codim_faceStratum (D := (diagram E f).toFlowCategoryDiagram)
          (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
          (FModule.Strata.top (diagram E f).X _ h')
      unfold cornerDim
      omega
    have h4 : ((GA.dimE (Atlas.chartAtlas A f t
          (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
          (I.image (faceIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f)
            ⟨k, h0, hn, rfl⟩ (FModule.Strata.top (diagram E f).X _ h'))) : ℕ) : ℤ) =
        (GA.dimE (Atlas.chartAtlas A f (t.omit k h0 hn)
          (FModule.Strata.top (diagram E f).X _ h')).atlas.lab I : ℤ) := by
      exact_mod_cast hdimE
    omega
  refine germPush_transport L1 L2 fm fE sq hdeg y _ _ _ ?_
    (Eq.mpr (congrArg (fun z => GermPush fE (L1.chi y) z _) hv1) G)
  refine HEq.trans ?_ (heq_of_eq hv2).symm
  have hpt : fE (L1.chi y) = L2.chi (fm y) := sq y
  have hv : HEq (c.faceIso (t.along f) k h0 hn (suppOmit f t k h0 hn h') (D1.g x) vE)
      (D2.fib _ ((orientationCore c f).faceIso t k h0 hn h' x v)) := by
    refine HEq.trans ?_ (D2.fib_heq _ _).symm
    refine HEq.trans ?_ (pfib_pfaceIso c f t k h0 hn h' x v).symm
    refine faceIso_heq c rfl HEq.rfl h0 hn h0 hn _ _ _ _ (by rw [hg1]) _ _ ?_
    exact (D1.fib_heq x v).trans (theta_heq c f _ _ (FlowTriple.along_omit f t k h0 hn)
      (kappa_omit f t k h0 hn h') x (ptOmit f t k h0 hn h' x) (ptOmit_heq f t k h0 hn h' x) v).symm
  exact TransportOrient.identification_congr _ _ rfl hfp.symm _ _ (heq_of_eq hpt) _ _ _ _ hv _ _
    HEq.rfl

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
