import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace CompareAssembly

open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
open ImplicitAtlas.Impl.Full.XP.Completion

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem square_exists {R : Type} [CommRing R] (F : HA.KComplex R X) (G : HA.CompactModule R X)
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (hj : VA.ZerothIso j)
    (hcomp : HA.comparison F) (q : ℤ) :
    ∃ c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
        HA.compactCechH (HA.CompactCech.moduleKComplex G) q,
      comparisonSquare F (HA.CompactCech.moduleKComplex G) j q c := by
  obtain ⟨h1, h2, h3⟩ := hcomp q
  have h4 := ImplicitAtlas.Full.EQ.coefficient_bijective_of_zerothIso j hj q
  let a := LinearEquiv.ofBijective (HA.augment F q) h1
  let t := LinearEquiv.ofBijective (HA.coefficient (HA.truncArrow F) q) h2
  let z0 := LinearEquiv.ofBijective (HA.coefficient (HA.zeroArrow F) q) h3
  let cj := LinearEquiv.ofBijective (HA.coefficient j q) h4
  exact ⟨a.trans (t.trans (z0.symm.trans cj)),
    fun z => ⟨z0.symm (t (a z)), z0.apply_symm_apply _, rfl⟩⟩

theorem normalized_gluing (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O) :
    NormalizedGluingStatement A R h O u e := by
  intro hlo he
  classical
  obtain ⟨θd, hdesc, θ, hdiag, hcont, hcompat⟩ := stalk_data A R h O hlo u e he
  obtain ⟨loc, hzr, hval, hcr⟩ := loc_data A R h O hlo θ hcont hcompat
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R h hlo
  have hUc : HA.gluingCover A.regularImage := AbsoluteRelative.regular_cover A
  have hS : ∀ I J x, x ∈ outsideFoot A I J ∪ A.boundary ↔
      x ∈ A.boundary ∨ x ∉ A.regularImage I ∩ A.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm]
  have hsub : ∀ I : Finset ι, A.boundary ⊆ outsideFoot A I I ∪ A.boundary :=
    fun I => Set.subset_union_right
  have hclosed : ∀ I : Finset ι, IsClosed (outsideFoot A I I ∪ A.boundary) := fun I =>
    (((A.regularImage_open I).inter (A.regularImage_open I)).isClosed_compl).union
      A.boundary_closed
  have hF : HA.pureKDiagram (AbsoluteRelative.relK A R h) := fun I J hIJ => (hP I J hIJ).1
  let E := relGluing A R h O hUc loc hzr hcr hS
  obtain ⟨hpure, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    A.regularImage hUc (vanishingOpen O A.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O A.boundary) (AbsoluteRelative.relK A R h)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  let ψ := inv φ
  have hψφ : ∀ (K : (KSet X)ᵒᵖ) x, (φ.app K).hom ((ψ.app K).hom x) = x := fun K x =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.app K) (IsIso.inv_hom_id φ)) x
  have hφψ : ∀ (K : (KSet X)ᵒᵖ) y, (ψ.app K).hom ((φ.app K).hom y) = y := fun K y =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.app K) (IsIso.hom_inv_id φ)) y
  let j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary) :=
    HA.CompactCech.moduleKArrow ψ
  have hzj : ∀ K : KSet X, zerothMap j K = ψ.app (op K) := by
    intro K
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ.app (op K))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom = _
    rw [HomologicalComplex.single_map_f_self]
    simp
  have hvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialRel A R I I).obj K).homology 0),
      (φ.app (op K)).hom (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
        ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0).hom z := by
    intro I K z
    have hII : I ⊆ I := Finset.Subset.refl I
    have hc : HA.alphaToCompactMap (AbsoluteRelative.pieceIso O A.boundary
            (outsideFoot A I I ∪ A.boundary) A.regularImage I I (hS I I)).inv ≫
          HA.gluingCounit (vanishingOpen O A.boundary) A.regularImage hUc I =
        HA.alphaToCompactMap (coeffInclusion O (hsub I)) := by
      unfold HA.gluingCounit
      rw [← HA.alphaToCompactMap_comp]
      refine congrArg HA.alphaToCompactMap ?_
      apply NatTrans.ext
      funext V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      exact Subtype.ext rfl
    have h1 := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) (hφ I))
      (((E.iso I I hII).inv.app (op K)).hom z)
    have hz' : ((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z) = z :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) (E.iso I I hII).inv_hom_id) z
    have hw : ((E.iso I I hII).inv.app (op K)).hom z =
        ((HA.alphaToCompactMap (AbsoluteRelative.pieceIso O A.boundary
            (outsideFoot A I I ∪ A.boundary) A.regularImage I I (hS I I)).inv).app (op K)).hom
          ((zerothMap (loc I I hII) K).hom z) := rfl
    have hcw := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) hc)
      ((zerothMap (loc I I hII) K).hom z)
    change (φ.app (op K)).hom (((HA.gluingCounit (vanishingOpen O A.boundary) A.regularImage
        hUc I).app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0).hom
        (((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) at h1
    rw [hz', hw] at h1
    exact (congrArg _ hcw.symm).trans h1
  have hψvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialRel A R I I).obj K).homology 0),
      (ψ.app (op K)).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0).hom z) =
        ((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
          ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z) := fun I K z => by
    rw [← hvertex I K z]
    exact hφψ _ _
  have hres1 : ∀ (I : Finset ι) (y : X) (z : ((partialRel A R I I).obj
        ⟨{y}, isCompact_singleton⟩).homology 0),
      (HA.resH (partialRel A R I I) 0 ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩
        (Set.Subset.refl _)).hom z = z := by
    intro I y z
    unfold HA.resH
    rw [(partialRel A R I I).res_id, HomologicalComplex.homologyMap_id]
    rfl
  have hloc_pt : ∀ (I : Finset ι) (y : X) (z : ((partialRel A R I I).obj
        ⟨{y}, isCompact_singleton⟩).homology 0),
      (show HA.openStalk (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) y from
        (zerothMap (loc I I (Finset.Subset.refl I)) ⟨{y}, isCompact_singleton⟩).hom z) =
        θd I y z := by
    intro I y z
    have h1 := hval I I (Finset.Subset.refl I) ⟨{y}, isCompact_singleton⟩ z y rfl
    rw [hdiag, hres1] at h1
    rw [← h1]
    have r1 : (HA.alphaToCompact (vanishingOpen O (outsideFoot A I I ∪ A.boundary))).res
        ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _) = 𝟙 _ :=
      (HA.alphaToCompact (vanishingOpen O (outsideFoot A I I ∪ A.boundary))).res_id _
    rw [r1]
    rfl
  have hvalue : ∀ (I : Finset ι) (K : KSet X) (x : X) (hx : x ∈ K.1)
      (z : ((partialRel A R I I).obj K).homology 0),
      (valueAt O A.boundary K x hx).hom ((zerothMap j K).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0).hom z)) =
        (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
          (θd I x ((HA.resH (partialRel A R I I) 0 K ⟨{x}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx)).hom z)) := by
    intro I K x hx z
    have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
    rw [hzj]
    refine (congrArg (valueAt O A.boundary K x hx).hom (hψvertex I K z)).trans ?_
    have h1 := hval I I (Finset.Subset.refl I) K z x hx
    rw [hdiag] at h1
    have h2 := ConcreteCategory.congr_hom
      (HA.aroundRes_stalkMap (coeffInclusion O (hsub I)) hxK)
      ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)
    have h2' : ((HA.alphaToCompact (vanishingOpen O A.boundary)).res K
          ⟨{x}, isCompact_singleton⟩ hxK).hom
          (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
        (HA.aroundStalkMap (coeffInclusion O (hsub I)) {x}).hom
          (((HA.alphaToCompact (vanishingOpen O (outsideFoot A I I ∪ A.boundary))).res K
            ⟨{x}, isCompact_singleton⟩ hxK).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) := by
      first | exact h2 | exact h2.symm
    refine Eq.trans (congrArg (HA.aroundStalkMap (vanishingIncl O A.boundary) {x}).hom h2') ?_
    refine (around_incl_coeffInclusion O (hsub I) x _).trans ?_
    exact congrArg _ h1
  have hpred : IsRelativeOrientationIdentification A R h O u e j := by
    refine ⟨fun K => ?_, fun I K x hx y p hy hN c w v => ?_⟩
    · rw [hzj]
      exact ConcreteCategory.bijective_of_isIso (ψ.app (op K))
    · have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
      have hval' := hvalue I K x hx
        (((twistedChains A R I I K).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap A R I K) _).hom c))
      have hrep := DiagCont.rep_restrict A R I K ⟨{x}, isCompact_singleton⟩ hxK _ hN c _ rfl
      have hpt := DiagCont.point_restrict A R I K ⟨{x}, isCompact_singleton⟩ hxK _
        (obsCross A R u I w v) (y, 0) (slice_point_mem A I K x hx y p)
        (slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p) c
      have hd := hdesc I x y p hy hN
        ((HomologicalComplex.homologyMap
          (DiagCont.sliceRestrict A R I K ⟨{x}, isCompact_singleton⟩ hxK) _).hom c) w v
      rw [hrep, ← hval', hpt] at hd
      refine Eq.trans ?_ hd
      rw [HomologicalComplex.homologyMap_comp]
      rfl
  refine ⟨loc, j, hzr, hpred, hcr, fun I _ K z => ?_⟩
  rw [hzj]
  exact hψvertex I K z

theorem proved
    (hA : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      VA.SliceQuasiIsoStatement A R)
    (hB : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
        VA.AbsoluteGluingStatement A R h O u e ∧
        ∃! j, VA.IsAbsoluteOrientationIdentification A R h O u e j) :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    pureComparison (A := A) (R := R) (h := h) ∧
    SliceQuasiIsoStatement (A := A) (R := R) ∧
    PartialPurityStatement (A := A) (R := R) ∧
    (∀ O : GA.OrientationSystem X R, PartialZerothStatement (A := A) (R := R) (O := O)) ∧
    OrientedComparisonStatement (A := A) (R := R) (h := h) := by
  intro X _ _ _ ι _ _ d A R _ h
  have hpure : pureComparison (A := A) (R := R) (h := h) :=
    AbsoluteRelative.proved X ι d A R h
  have hslice : SliceQuasiIsoStatement (A := A) (R := R) := hA X ι d A R
  have hpart : PartialPurityStatement (A := A) (R := R) :=
    ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R
  have hz : ∀ O : GA.OrientationSystem X R, PartialZerothStatement (A := A) (R := R) (O := O) := by
    intro O hU hlo hO I J hIJ
    obtain ⟨⟨locR, hR, -⟩, ⟨locA, hAb, -⟩⟩ :=
      ImplicitAtlas.Impl.Full.VA.PartialOrientation.proved X ι d A R hU O hlo hO
    exact ⟨⟨locR I J hIJ, hR I J hIJ⟩, ⟨locA I J hIJ, hAb I J hIJ⟩⟩
  refine ⟨hpure, hslice, hpart, hz, fun hlo => ⟨hpure, hslice, hpart, fun O e he => ?_⟩⟩
  have u : GA.NormalProductLaws A R := normalProductLaws ι X d A R
  obtain ⟨-, hrel, hcabs, hcrel⟩ := hpure hlo
  obtain ⟨hglue, habs⟩ := hB X ι d A R h O hlo u e he
  obtain ⟨hrelex, -⟩ := atlas_identification A R h O hlo u e he
  refine ⟨u, hz O, normalized_gluing A R h O u e, hglue, hrelex, habs, fun q => ?_, fun q => ?_⟩
  · obtain ⟨j, hj, -⟩ := hrelex
    obtain ⟨c, hc⟩ := square_exists (virtualRel A R h) (orientationSections O A.boundary) j hj.1 hcrel q
    exact ⟨c, u, e, he, j, hj, hc⟩
  · obtain ⟨j, hj, -⟩ := habs
    obtain ⟨c, hc⟩ := square_exists (virtualAbs A R h) (orientationSections O ∅) j hj.1 hcabs q
    exact ⟨c, u, e, he, j, hj, hc⟩

end CompareAssembly
