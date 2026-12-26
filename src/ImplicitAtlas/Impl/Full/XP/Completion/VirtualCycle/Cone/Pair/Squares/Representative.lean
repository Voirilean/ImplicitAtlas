import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic

/-!
# A representative from the diagonal slices at a boundary point

Over a boundary point every degree zero class of the vertex `(I, I)` of the absolute complex has a
representative whose two components come from the diagonal slices.  Only the quasi-isomorphisms
of the two slice maps and the vanishing of the relative stalk are used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle homologyπ_eq_zero)

theorem extend_d_inv {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (m q q' : ℤ) (n n' : ℕ) (hn : (chainIndex m).f n = q) (hn' : (chainIndex m).f n' = q')
    (w : C.X n) :
    (C.extend (chainIndex m)).d q q' ((C.extendXIso (chainIndex m) hn).inv w) =
      (C.extendXIso (chainIndex m) hn').inv (C.d n n' w) := by
  rw [C.extend_d_eq (chainIndex m) hn hn']
  simp only [ModuleCat.comp_apply]
  rw [show (C.extendXIso (chainIndex m) hn).hom ((C.extendXIso (chainIndex m) hn).inv w) = w from
    (C.extendXIso (chainIndex m) hn).inv_hom_id_apply w]

theorem extendXIso_inv_injective {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (m q : ℤ) (n : ℕ) (hn : (chainIndex m).f n = q) :
    Function.Injective (C.extendXIso (chainIndex m) hn).inv :=
  ((ConcreteCategory.isIso_iff_bijective (C.extendXIso (chainIndex m) hn).inv).1 inferInstance).1

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem representative (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (hlo : GA.LocallyOrientable A) (I : Finset ι) (y : X) (hy : y ∈ A.boundary) (M : ℕ)
    (hM : (chainIndex (chainShift A)).f M = 1)
    (hM1 : (chainIndex (chainShift A)).f (M + 1) = 0)
    (w : ((partialAbs A R I I).obj ⟨{y}, isCompact_singleton⟩).homology 0) :
    ∃ (a : (boundarySliceChains A R I ⟨{y}, isCompact_singleton⟩).X M)
      (b : (sliceChains A R I ⟨{y}, isCompact_singleton⟩).X (M + 1))
      (z : ((partialAbs A R I I).obj ⟨{y}, isCompact_singleton⟩).cycles 0),
      (boundarySliceChains A R I ⟨{y}, isCompact_singleton⟩).d M
        ((ComplexShape.down ℕ).next M) a = 0 ∧
      (((partialAbs A R I I).obj ⟨{y}, isCompact_singleton⟩).iCycles 0).hom z =
        ((((boundaryChains A R I I ⟨{y}, isCompact_singleton⟩).extendXIso
              (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I ⟨{y}, isCompact_singleton⟩).f M).hom a),
          ((twistedChains A R I I ⟨{y}, isCompact_singleton⟩).extendXIso
              (chainIndex (chainShift A)) hM1).inv.hom
            (((sliceChainMap A R I ⟨{y}, isCompact_singleton⟩).f (M + 1)).hom b)) :
          ((boundaryK A R I I).obj ⟨{y}, isCompact_singleton⟩).X (0 + 1) ×
            ((partialRel A R I I).obj ⟨{y}, isCompact_singleton⟩).X 0) ∧
      (((partialAbs A R I I).obj ⟨{y}, isCompact_singleton⟩).homologyπ 0).hom z = w := by
  classical
  let Ky : KSet X := ⟨{y}, isCompact_singleton⟩
  obtain ⟨zc, hzc⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.π_surjective
      (C := (partialAbs A R I I).obj Ky) 0 w
  obtain ⟨x, y0, hxy⟩ : ∃ (x : ((boundaryK A R I I).obj Ky).X (0 + 1))
      (y0 : ((partialRel A R I I).obj Ky).X 0),
      (((partialAbs A R I I).obj Ky).iCycles 0).hom zc =
        ((x, y0) : ((boundaryK A R I I).obj Ky).X (0 + 1) ×
          ((partialRel A R I I).obj Ky).X 0) :=
    ⟨_, _, rfl⟩
  have hcyc : ((partialAbs A R I I).obj Ky).d 0 (0 + 1)
      (((partialAbs A R I I).obj Ky).iCycles 0 zc) = 0 :=
    ConcreteCategory.congr_hom (((partialAbs A R I I).obj Ky).iCycles_d 0 (0 + 1)) zc
  have h' := (partialAbs_d A R I I Ky 0 x y0).symm.trans
    ((congrArg (((partialAbs A R I I).obj Ky).d 0 (0 + 1)).hom hxy.symm).trans hcyc)
  have hdx : ((boundaryK A R I I).obj Ky).d (0 + 1) (0 + 1 + 1) x = 0 :=
    neg_eq_zero.1 (congrArg Prod.fst h')
  have hdy : ((boundaryArrow A R I I).app Ky).f (0 + 1) x +
      ((partialRel A R I I).obj Ky).d 0 (0 + 1) y0 = 0 := congrArg Prod.snd h'
  let bc := boundaryChains A R I I Ky
  let tc := twistedChains A R I I Ky
  let bs := boundarySliceChains A R I Ky
  let sc := sliceChains A R I Ky
  let bsm := boundarySliceChainMap A R I Ky
  let sm := sliceChainMap A R I Ky
  have hM' : (chainIndex (chainShift A)).f M = 0 + 1 := hM
  let xc : bc.X M := (bc.extendXIso (chainIndex (chainShift A)) hM').hom x
  have hx' : (bc.extendXIso (chainIndex (chainShift A)) hM').inv xc = x :=
    (bc.extendXIso (chainIndex (chainShift A)) hM').hom_inv_id_apply x
  have hxc : bc.d M ((ComplexShape.down ℕ).next M) xc = 0 := by
    rw [ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.down_next]
    exact ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.chain_d_of_extend R bc
      (chainShift A) (0 + 1) (0 + 1 + 1) M hM' rfl xc
      ((congrArg (((boundaryK A R I I).obj Ky).d (0 + 1) (0 + 1 + 1)).hom hx').trans hdx)
  have hqB := ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d A R) h hlo I Ky).2
  have hqS := ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d A R) h hlo I Ky).1
  have hbB : Function.Bijective (HomologicalComplex.homologyMap bsm M) := by
    haveI := hqB
    exact (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap bsm M)).1 inferInstance
  have hbS : Function.Bijective (HomologicalComplex.homologyMap sm M) := by
    haveI := hqS
    exact (ConcreteCategory.isIso_iff_bijective
      (HomologicalComplex.homologyMap sm M)).1 inferInstance
  obtain ⟨c0, hc0⟩ := hbB.2 (DiagPoint.cls bc M xc hxc)
  obtain ⟨a, ha, rfl⟩ := DiagPoint.cls_surj _ _ c0
  have hbsm := DiagPoint.map_cycle _ _ bsm a ha
  have hca : DiagPoint.cls bc M (bsm.f M a) hbsm = DiagPoint.cls bc M xc hxc :=
    (DiagPoint.map_cls _ _ bsm a ha hbsm).symm.trans hc0
  obtain ⟨x0, hx0⟩ : ∃ x0 : bc.X (M + 1), bc.d (M + 1) M x0 = xc - bsm.f M a := by
    obtain ⟨zx, hzx⟩ := lift_cycle bc M xc hxc
    obtain ⟨za, hza⟩ := lift_cycle bc M (bsm.f M a) hbsm
    have h0 : bc.homologyπ M (zx - za) = 0 := by
      rw [map_sub, sub_eq_zero,
        ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.homologyπ_eq_cls R bc M zx xc hxc hzx,
        ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.homologyπ_eq_cls R bc M za _ hbsm hza]
      exact hca.symm
    obtain ⟨x0, hx0⟩ := (homologyπ_eq_zero bc M (zx - za)).1 h0
    exact ⟨x0, hx0.trans (by rw [map_sub, hzx, hza])⟩
  let ext0 : ((boundaryK A R I I).obj Ky).X 0 :=
    (bc.extendXIso (chainIndex (chainShift A)) hM1).inv x0
  let sa : ((boundaryK A R I I).obj Ky).X (0 + 1) :=
    (bc.extendXIso (chainIndex (chainShift A)) hM').inv (bsm.f M a)
  have hdext : ((boundaryK A R I I).obj Ky).d 0 (0 + 1) ext0 = x - sa := by
    refine (extend_d_inv bc (chainShift A) 0 (0 + 1) (M + 1) M hM1 hM' x0).trans ?_
    rw [hx0, map_sub]
    exact congrArg (fun t => t - sa) hx'
  -- the boundary slice chain bounds in the slice
  have hjfix : sm.f M ((Stokes.jfix A R I Ky).f M a) =
      (boundaryChainIncl A R I I Ky).f M (bsm.f M a) :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.f M) (Stokes.jfix_square A R I Ky)) a
  let ja := (Stokes.jfix A R I Ky).f M a
  have hja : sc.d M ((ComplexShape.down ℕ).next M) ja = 0 :=
    DiagPoint.map_cycle _ _ (Stokes.jfix A R I Ky) a ha
  have hbdy : ((boundaryArrow A R I I).app Ky).f (0 + 1) sa =
      (tc.extendXIso (chainIndex (chainShift A)) hM').inv (sm.f M ja) := by
    refine (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.extendMap_apply R
      (boundaryChainIncl A R I I Ky) (chainShift A) (0 + 1) M hM' (bsm.f M a)).trans ?_
    exact congrArg _ hjfix.symm
  let y1 : ((partialRel A R I I).obj Ky).X 0 := y0 + ((boundaryArrow A R I I).app Ky).f 0 ext0
  let yc : tc.X (M + 1) := (tc.extendXIso (chainIndex (chainShift A)) hM1).hom y1
  have hy1 : (tc.extendXIso (chainIndex (chainShift A)) hM1).inv yc = y1 :=
    (tc.extendXIso (chainIndex (chainShift A)) hM1).hom_inv_id_apply y1
  have hcomm : ((partialRel A R I I).obj Ky).d 0 (0 + 1)
        (((boundaryArrow A R I I).app Ky).f 0 ext0) =
      ((boundaryArrow A R I I).app Ky).f (0 + 1)
        (((boundaryK A R I I).obj Ky).d 0 (0 + 1) ext0) :=
    ConcreteCategory.congr_hom (((boundaryArrow A R I I).app Ky).comm 0 (0 + 1)) ext0
  have hdy1 : ((partialRel A R I I).obj Ky).d 0 (0 + 1) y1 =
      -((boundaryArrow A R I I).app Ky).f (0 + 1) sa := by
    have e1 : ((partialRel A R I I).obj Ky).d 0 (0 + 1) y1 =
        ((partialRel A R I I).obj Ky).d 0 (0 + 1) y0 +
          (((boundaryArrow A R I I).app Ky).f (0 + 1) x -
            ((boundaryArrow A R I I).app Ky).f (0 + 1) sa) := by
      refine (map_add _ _ _).trans (congrArg _ (hcomm.trans ?_))
      rw [hdext, map_sub]
    rw [e1, eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ hdy
    abel
  have hdyc : tc.d (M + 1) M yc = -(sm.f M ja) := by
    apply extendXIso_inv_injective tc (chainShift A) (0 + 1) M hM'
    refine (extend_d_inv tc (chainShift A) 0 (0 + 1) (M + 1) M hM1 hM' yc).symm.trans ?_
    rw [map_neg, ← hbdy, ← hdy1]
    exact congrArg (((partialRel A R I I).obj Ky).d 0 (0 + 1)).hom hy1
  have hclsja : DiagPoint.cls sc M ja hja = 0 := by
    apply hbS.1
    have hsm := DiagPoint.map_cycle _ _ sm ja hja
    rw [map_zero, DiagPoint.map_cls _ _ sm ja hja hsm]
    refine (DiagPoint.cls_eq_zero _ _ _ _).2 ⟨-yc, ?_⟩
    rw [map_neg, hdyc, neg_neg]
  obtain ⟨b0, hb0⟩ := (DiagPoint.cls_eq_zero _ _ _ _).1 hclsja
  let v : tc.X (M + 1) := yc + sm.f (M + 1) b0
  have hsmd : tc.d (M + 1) M (sm.f (M + 1) b0) = sm.f M ja := by
    refine (ConcreteCategory.congr_hom (sm.comm (M + 1) M) b0).trans ?_
    exact congrArg (sm.f M) hb0
  have hdv : tc.d (M + 1) ((ComplexShape.down ℕ).next (M + 1)) v = 0 := by
    rw [ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.down_next]
    change tc.d (M + 1) M (yc + sm.f (M + 1) b0) = 0
    rw [map_add, hdyc, hsmd, neg_add_cancel]
  have hsub : Subsingleton (tc.homology (M + 1)) := by
    have h0 : Subsingleton (((partialRel A R I I).obj Ky).homology 0) :=
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d A R h hlo I I
        (Finset.Subset.refl I) y).2 (Or.inr hy)
    have hinj := ((ConcreteCategory.isIso_iff_bijective
      (tc.extendHomologyIso (chainIndex (chainShift A)) hM1).inv).1 inferInstance).1
    exact ⟨fun s t => hinj (h0.elim _ _)⟩
  obtain ⟨cc, hcc⟩ := (DiagPoint.cls_eq_zero tc (M + 1) v hdv).1 (hsub.elim _ _)
  have hm1 : (chainIndex (chainShift A)).f (M + 1 + 1) = -1 := by
    change chainShift A - ((M + 1 + 1 : ℕ) : ℤ) = -1
    change chainShift A - ((M + 1 : ℕ) : ℤ) = 0 at hM1
    omega
  let ecc : ((partialRel A R I I).obj Ky).X (-1) :=
    (tc.extendXIso (chainIndex (chainShift A)) hm1).inv cc
  let ι0 : tc.X (M + 1) →ₗ[R] ((partialRel A R I I).obj Ky).X 0 :=
    (tc.extendXIso (chainIndex (chainShift A)) hM1).inv.hom
  have hy1' : ι0 yc = y1 := hy1
  have hdecc : ((partialRel A R I I).obj Ky).d (-1) 0 ecc = y1 + ι0 (sm.f (M + 1) b0) := by
    have e1 : ((partialRel A R I I).obj Ky).d (-1) 0 ecc = ι0 v := by
      refine (extend_d_inv tc (chainShift A) (-1) 0 (M + 1 + 1) (M + 1) hm1 hM1 cc).trans ?_
      exact congrArg ι0 hcc
    rw [e1, ← hy1']
    exact map_add ι0 yc (sm.f (M + 1) b0)
  let uel : ((partialAbs A R I I).obj Ky).X (-1) :=
    ((ext0, -ecc) : ((boundaryK A R I I).obj Ky).X 0 × ((partialRel A R I I).obj Ky).X (-1))
  have hdu : ((partialAbs A R I I).obj Ky).d (-1) 0 uel =
      ((-(x - sa), ((boundaryArrow A R I I).app Ky).f 0 ext0 +
          ((partialRel A R I I).obj Ky).d (-1) 0 (-ecc)) :
        ((boundaryK A R I I).obj Ky).X (0 + 1) × ((partialRel A R I I).obj Ky).X 0) := by
    refine (partialAbs_d A R I I Ky (-1) (by exact ext0) (-ecc)).trans ?_
    refine Prod.ext ?_ rfl
    change -(((boundaryK A R I I).obj Ky).d 0 (0 + 1) ext0) = -(x - sa)
    rw [hdext]
  let z1 : ((partialAbs A R I I).obj Ky).X 0 :=
    ((partialAbs A R I I).obj Ky).iCycles 0 zc + ((partialAbs A R I I).obj Ky).d (-1) 0 uel
  have hz1 : z1 =
      ((sa, ι0 (sm.f (M + 1) (-b0))) :
        ((boundaryK A R I I).obj Ky).X (0 + 1) × ((partialRel A R I I).obj Ky).X 0) := by
    refine (congrArg₂ (fun s t : ((partialAbs A R I I).obj Ky).X 0 => s + t) hxy hdu).trans ?_
    refine Prod.ext ?_ ?_
    · change x + -(x - sa) = sa
      abel
    · change y0 + (((boundaryArrow A R I I).app Ky).f 0 ext0 +
          ((partialRel A R I I).obj Ky).d (-1) 0 (-ecc)) = ι0 (sm.f (M + 1) (-b0))
      have e1 : ((partialRel A R I I).obj Ky).d (-1) 0 (-ecc) =
          -(y1 + ι0 (sm.f (M + 1) b0)) := by
        rw [map_neg, hdecc]
      have e2 : ι0 (sm.f (M + 1) (-b0)) = -ι0 (sm.f (M + 1) b0) := by
        rw [map_neg, map_neg]
      rw [e1, e2]
      dsimp only [y1]
      abel
  have hz1cyc : ((partialAbs A R I I).obj Ky).d 0 (0 + 1) z1 = 0 := by
    have hdd : ((partialAbs A R I I).obj Ky).d 0 (0 + 1)
        (((partialAbs A R I I).obj Ky).d (-1) 0 uel) = 0 :=
      ConcreteCategory.congr_hom
        (((partialAbs A R I I).obj Ky).d_comp_d (-1) 0 (0 + 1)) uel
    refine (map_add _ _ _).trans ?_
    rw [hcyc, hdd, add_zero]
  obtain ⟨zP, hzP⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.exists_cycle
      (C := (partialAbs A R I I).obj Ky) 0 (0 + 1) rfl z1 hz1cyc
  have hπ : ((partialAbs A R I I).obj Ky).homologyπ 0 zP = w := by
    rw [← hzc]
    apply sub_eq_zero.1
    rw [← map_sub]
    refine (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.π_eq_zero_iff
      (C := (partialAbs A R I I).obj Ky) (-1) 0 (by norm_num) (zP - zc)).2 ⟨uel, ?_⟩
    rw [map_sub, hzP]
    dsimp only [z1]
    abel
  exact ⟨a, -b0, zP, ha, hzP.trans hz1, hπ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
