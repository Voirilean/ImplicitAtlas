import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Stalks
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Chains
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.HA.PureStalkGluing.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic

/-!
# Pardon, the absolute half of Proposition 4.3.3 and Theorem 4.3.4 on finite atlases

The local identifications of the partial complexes are glued on the homotopy colimit
(Lemma A.8.2).  The stalk clauses are read from the diagonal stalk isomorphisms at interior
points and, through the boundary atlas, at boundary points.  Uniqueness is local.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Impl.Full.XP.Completion
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (castPt edgeSwap edgeSwapMap edgeSwap_mapsTo
  regDim_boundaryAtlas)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem partialAbs_res_apply (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I J : Finset ι)
    (K L : KSet X) (h : L.1 ⊆ K.1) (q : ℤ) (x : ((boundaryK A R I J).obj K).X (q + 1))
    (y : ((partialRel A R I J).obj K).X q) :
    (((partialAbs A R I J).res K L h).f q
        ((x, y) : ((boundaryK A R I J).obj K).X (q + 1) × ((partialRel A R I J).obj K).X q) :
      ((boundaryK A R I J).obj L).X (q + 1) × ((partialRel A R I J).obj L).X q) =
      ((((boundaryK A R I J).res K L h).f (q + 1) x, ((partialRel A R I J).res K L h).f q y) :
        ((boundaryK A R I J).obj L).X (q + 1) × ((partialRel A R I J).obj L).X q) := rfl

theorem PI_bijective (A : GA.Atlas X ι d) (R : Type) [CommRing R] (I J : Finset ι) (K : KSet X)
    (h : ∀ q, Subsingleton (((boundaryK A R I J).obj K).X q)) :
    Function.Bijective (PI A R I J K) := by
  let p : (partialAbs A R I J).obj K ⟶ (partialRel A R I J).obj K :=
    { f := fun n => ModuleCat.ofHom (LinearMap.snd R (((boundaryK A R I J).obj K).X (n + 1))
        (((partialRel A R I J).obj K).X n))
      comm' := fun n m hnm => by
        change n + 1 = m at hnm
        subst hnm
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        obtain ⟨x, y⟩ := (z : ((boundaryK A R I J).obj K).X (n + 1) ×
          ((partialRel A R I J).obj K).X n)
        have hx : x = 0 := (h (n + 1)).elim _ _
        have hd := partialAbs_d A R I J K n x y
        change ((partialRel A R I J).obj K).d n (n + 1) y =
          (((partialAbs A R I J).obj K).d n (n + 1) (x, y) :
            ((boundaryK A R I J).obj K).X (n + 1 + 1) ×
              ((partialRel A R I J).obj K).X (n + 1)).2
        rw [hd]
        change _ = ((boundaryArrow A R I J).app K).f (n + 1) x +
          ((partialRel A R I J).obj K).d n (n + 1) y
        rw [hx, map_zero, zero_add] }
  have e1 : (partialIncl A R I J).app K ≫ p = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun y => ?_
    change (((partialIncl A R I J).app K).f n y :
      ((boundaryK A R I J).obj K).X (n + 1) × ((partialRel A R I J).obj K).X n).2 = y
    rw [partialIncl_apply]
  have e2 : p ≫ (partialIncl A R I J).app K = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨x, y⟩ := (z : ((boundaryK A R I J).obj K).X (n + 1) ×
      ((partialRel A R I J).obj K).X n)
    have hx : x = 0 := (h (n + 1)).elim _ _
    change ((partialIncl A R I J).app K).f n y = (x, y)
    rw [partialIncl_apply, hx]
  have e1' := congrArg (fun f => HomologicalComplex.homologyMap f 0) e1
  have e2' := congrArg (fun f => HomologicalComplex.homologyMap f 0) e2
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e1' e2'
  refine Function.bijective_iff_has_inverse.2 ⟨(HomologicalComplex.homologyMap p 0).hom,
    fun w => ?_, fun w => ?_⟩
  · exact ConcreteCategory.congr_hom e1' w
  · exact ConcreteCategory.congr_hom e2' w

theorem valueAt_bijective {R : Type} [CommRing R] (O : GA.OrientationSystem X R) (y : X) :
    Function.Bijective (valueAt O ∅ ⟨{y}, isCompact_singleton⟩ y rfl).hom := by
  have r1 : (orientationSections O ∅).res ⟨{y}, isCompact_singleton⟩ ⟨{y}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr rfl) = 𝟙 _ := (orientationSections O ∅).res_id _
  unfold valueAt
  rw [r1, Category.id_comp]
  exact DiagPoint.vanishing_stalk_bijective R O ∅ isClosed_empty y (Set.not_mem_empty y)

theorem chainShift_dA (A : GA.Atlas X ι d) :
    chainShift (BdStalk.dA A) = chainShift A - 1 := by
  unfold chainShift
  have : GA.dimE (BdStalk.dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl
  omega

/-- The compatible system of isomorphisms of Lemma A.8.2 given by the local identifications. -/
def absGluing (B : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
    (O : GA.OrientationSystem X R) (hUc : HA.gluingCover B.regularImage)
    (loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialAbs B R I J))
        (orientationComplex O (outsideFoot B I J)))
    (hzr : ∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ))
    (hcr : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
        (hsub : outsideFoot B I' J' ⊆ outsideFoot B I J)
        (K : KSet X) (z : ((partialAbs B R I J).obj K).homology 0),
        zerothMap (loc I' J' b) K
            (HomologicalComplex.homologyMap
              (transitionWeight B.lab R h J J' • (absTransfer B R I J a b c).app K) 0 z) =
          (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
            (zerothMap (loc I J hIJ) K z))
    (hS : ∀ I J x, x ∈ outsideFoot B I J ↔
      x ∈ (∅ : Set X) ∨ x ∉ B.regularImage I ∩ B.regularImage J) :
    HA.GluingIsos (vanishingOpen O ∅) B.regularImage hUc (AbsoluteRelative.absK B R h) :=
  { iso := fun I J hIJ => AbsoluteRelative.alphaIso
      (AbsoluteRelative.pieceIso O ∅ (outsideFoot B I J) B.regularImage
        I J (hS I J)) ≪≫ (AbsoluteRelative.zerothIso (loc I J hIJ) (hzr I J hIJ)).symm
    compat := by
      intro I J I' J' a b c
      have hsub : outsideFoot B I' J' ⊆ outsideFoot B I J :=
        fun x hx => (hS I J x).2
          (((hS I' J' x).1 hx).imp_right
            (fun hn hm => hn (hUc.piece_subset a b c hm)))
      have hpm : HA.gluingPieceMap (vanishingOpen O ∅) B.regularImage hUc a b c ≫
            (AbsoluteRelative.pieceIso O ∅ (outsideFoot B I' J')
              B.regularImage I' J' (hS I' J')).hom =
          (AbsoluteRelative.pieceIso O ∅ (outsideFoot B I J)
              B.regularImage I J (hS I J)).hom ≫ coeffInclusion O hsub := by
        apply NatTrans.ext
        funext V
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact Subtype.ext rfl
      have hz : (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c)))
              (hzr I J _)).hom ≫ HA.alphaToCompactMap (coeffInclusion O hsub) =
          HA.homologyModuleMap ((AbsoluteRelative.absK B R h).map (a.trans (b.trans c)) b a c) 0 ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).hom := by
        apply NatTrans.ext
        funext K
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact (hcr I J I' J' a b c (a.trans (b.trans c)) hsub K.unop z).symm
      have hz' : HA.alphaToCompactMap (coeffInclusion O hsub) ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).inv =
          (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c))) (hzr I J _)).inv ≫
            HA.homologyModuleMap
              ((AbsoluteRelative.absK B R h).map (a.trans (b.trans c)) b a c) 0 := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hz
      change HA.alphaToCompactMap
            (HA.gluingPieceMap (vanishingOpen O ∅) B.regularImage hUc a b c) ≫
          (HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
              (outsideFoot B I' J') B.regularImage I' J' (hS I' J')).hom ≫
            (AbsoluteRelative.zerothIso (loc I' J' b) (hzr I' J' b)).inv) =
        (HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
              (outsideFoot B I J) B.regularImage I J (hS I J)).hom ≫
            (AbsoluteRelative.zerothIso (loc I J (a.trans (b.trans c))) (hzr I J _)).inv) ≫
          HA.homologyModuleMap ((AbsoluteRelative.absK B R h).map (a.trans (b.trans c)) b a c) 0
      rw [← Category.assoc, ← HA.alphaToCompactMap_comp, hpm, HA.alphaToCompactMap_comp,
        Category.assoc, Category.assoc, hz'] }

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
        AbsoluteGluingStatement A R h O u e ∧
        ∃! j, IsAbsoluteOrientationIdentification A R h O u e j := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo u e he
  classical
  obtain ⟨loc, hzr, hcr, θd, hdesc, Obd, eb, heb, ub, τ, hτ, θB, hdescB, hρ⟩ :=
    abs_data A R hU O hlo u e he
  choose ρ hρK hρbd hρint using hρ
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo
  have hUc : HA.gluingCover A.regularImage := AbsoluteRelative.regular_cover A
  have hS : ∀ I J x, x ∈ outsideFoot A I J ↔
      x ∈ (∅ : Set X) ∨ x ∉ A.regularImage I ∩ A.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_empty_iff_false, false_or, Set.mem_compl_iff]
  have hsub : ∀ I : Finset ι, (∅ : Set X) ⊆ outsideFoot A I I := fun I => Set.empty_subset _
  have hclosed : ∀ I : Finset ι, IsClosed (outsideFoot A I I) := fun I =>
    ((A.regularImage_open I).inter (A.regularImage_open I)).isClosed_compl
  have hF : HA.pureKDiagram (AbsoluteRelative.absK A R hU) := fun I J hIJ => (hP I J hIJ).2
  let E := absGluing A R hU O hUc loc hzr hcr hS
  obtain ⟨hpure, φ, ⟨hφiso, hφ⟩, -⟩ := HA.PureGluingProof.pureGluing R X ι
    A.regularImage hUc (vanishingOpen O ∅)
    (AbsoluteRelative.vanishingOpen_sheaf O ∅) (AbsoluteRelative.absK A R hU)
    (fun a b hab => (hF a b hab).1) hF E
  haveI := hφiso
  let ψ := inv φ
  have hφψ : ∀ (K : (KSet X)ᵒᵖ) y, (ψ.app K).hom ((φ.app K).hom y) = y := fun K y =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.app K) (IsIso.hom_inv_id φ)) y
  let j : HA.KArrow (HA.degreeZero (virtualAbs A R hU)) (orientationComplex O ∅) :=
    HA.CompactCech.moduleKArrow ψ
  have hzj : ∀ K : KSet X, zerothMap j K = ψ.app (op K) := by
    intro K
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ.app (op K))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom = _
    rw [HomologicalComplex.single_map_f_self]
    simp
  have hvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialAbs A R I I).obj K).homology 0),
      (φ.app (op K)).hom (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
        ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R hU K) I) 0).hom z := by
    intro I K z
    have hII : I ⊆ I := Finset.Subset.refl I
    have hc : HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
            (outsideFoot A I I) A.regularImage I I (hS I I)).inv ≫
          HA.gluingCounit (vanishingOpen O ∅) A.regularImage hUc I =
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
        ((HA.alphaToCompactMap (AbsoluteRelative.pieceIso O ∅
            (outsideFoot A I I) A.regularImage I I (hS I I)).inv).app (op K)).hom
          ((zerothMap (loc I I hII) K).hom z) := rfl
    have hcw := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op K)) hc)
      ((zerothMap (loc I I hII) K).hom z)
    change (φ.app (op K)).hom (((HA.gluingCounit (vanishingOpen O ∅) A.regularImage
        hUc I).app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R hU K) I) 0).hom
        (((E.iso I I hII).hom.app (op K)).hom (((E.iso I I hII).inv.app (op K)).hom z)) at h1
    rw [hz', hw] at h1
    exact (congrArg _ hcw.symm).trans h1
  have hψvertex : ∀ (I : Finset ι) (K : KSet X) (z : ((partialAbs A R I I).obj K).homology 0),
      (ψ.app (op K)).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R hU K) I) 0).hom z) =
        ((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
          ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z) := fun I K z => by
    rw [← hvertex I K z]
    exact hφψ _ _
  have hvalue : ∀ (I : Finset ι) (K : KSet X) (x : X) (hx : x ∈ K.1)
      (z : ((partialAbs A R I I).obj K).homology 0),
      (valueAt O ∅ K x hx).hom ((zerothMap j K).hom
          ((HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R hU K) I) 0).hom z)) =
        ρ I x ((HA.resH (partialAbs A R I I) 0 K ⟨{x}, isCompact_singleton⟩
          (Set.singleton_subset_iff.2 hx)).hom z) := by
    intro I K x hx z
    have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
    rw [hzj]
    refine (congrArg (valueAt O ∅ K x hx).hom (hψvertex I K z)).trans ?_
    have h2 := ConcreteCategory.congr_hom
      (HA.aroundRes_stalkMap (coeffInclusion O (hsub I)) hxK)
      ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)
    have h2' : ((HA.alphaToCompact (vanishingOpen O ∅)).res K
          ⟨{x}, isCompact_singleton⟩ hxK).hom
          (((HA.alphaToCompactMap (coeffInclusion O (hsub I))).app (op K)).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) =
        (HA.aroundStalkMap (coeffInclusion O (hsub I)) {x}).hom
          (((HA.alphaToCompact (vanishingOpen O (outsideFoot A I I))).res K
            ⟨{x}, isCompact_singleton⟩ hxK).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom z)) := by
      first | exact h2 | exact h2.symm
    refine Eq.trans (congrArg (HA.aroundStalkMap (vanishingIncl O ∅) {x}).hom h2') ?_
    refine (around_incl_coeffInclusion O (hsub I) x _).trans ?_
    exact hρK I x K hx z
  have hpred : IsAbsoluteOrientationIdentification A R hU O u e j := by
    refine ⟨fun K => ?_, ?_, ?_⟩
    · rw [hzj]
      exact ConcreteCategory.bijective_of_isIso (ψ.app (op K))
    · intro I K N hN z a' b hz x hx s y p hy hNe w v ζ b' hbb' hζ
      subst hNe
      obtain rfl : b = b' := eq_of_heq hbb'
      have hxb : x ∉ A.boundary := fun hb =>
        hy ((A.compatible.2.2.2.2.2.2 ∅ I y.val (A.base x) p).2 hb)
      have hxK : (⟨{x}, isCompact_singleton⟩ : KSet X).1 ⊆ K.1 := Set.singleton_subset_iff.2 hx
      have hKx : ∀ z ∈ (⟨{x}, isCompact_singleton⟩ : KSet X).1, z ∉ A.boundary := fun z hz' => by
        rw [Set.mem_singleton_iff.1 hz']
        exact hxb
      have hsv : (valueAt O ∅ K x hx).hom s =
          ρ I x ((HA.resH (partialAbs A R I I) 0 K ⟨{x}, isCompact_singleton⟩ hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z)) := hvalue I K x hx _
      let Kx : KSet X := ⟨{x}, isCompact_singleton⟩
      let bx := (DiagCont.sliceRestrict A R I K Kx hxK).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) b
      let zx := HomologicalComplex.cyclesMap ((partialAbs A R I I).res K Kx hxK) 0 z
      let yx := ((twistedChains A R I I Kx).extendXIso (chainIndex (chainShift A)) hN).inv.hom
        (((sliceChainMap A R I Kx).f (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom bx)
      have hb0 : ∀ q, Subsingleton (((boundaryK A R I I).obj Kx).X q) :=
        fun q => boundaryK_subsingleton A R I I Kx hKx q
      have hzx : ((partialAbs A R I I).obj Kx).iCycles 0 zx =
          ((0, yx) : ((boundaryK A R I I).obj Kx).X (0 + 1) ×
            ((partialRel A R I I).obj Kx).X 0) := by
        refine (Stokes.map_cycle0 _ _).trans ?_
        refine (congrArg _ hz).trans ?_
        refine (partialAbs_res_apply A R I I K Kx hxK 0 a' _).trans ?_
        refine Prod.ext ((hb0 (0 + 1)).elim _ _) ?_
        refine (extendMap_apply R (twistedRestrict A R I I K Kx hxK) _ 0 _ hN _).trans
          (congrArg _ ?_)
        exact (ConcreteCategory.congr_hom (congrArg (fun g => g.f _)
          (DiagCont.slice_square A R I K Kx hxK)) b).symm
      have hdz : ((partialAbs A R I I).obj Kx).d 0 (0 + 1)
          (((partialAbs A R I I).obj Kx).iCycles 0 zx) = 0 :=
        ConcreteCategory.congr_hom (((partialAbs A R I I).obj Kx).iCycles_d 0 (0 + 1)) zx
      have hdy : ((partialRel A R I I).obj Kx).d 0 (0 + 1) yx = 0 := by
        have h2 := congrArg Prod.snd ((partialAbs_d A R I I Kx 0 0 yx).symm.trans
          ((congrArg (((partialAbs A R I I).obj Kx).d 0 (0 + 1)).hom hzx.symm).trans hdz))
        change ((boundaryArrow A R I I).app Kx).f (0 + 1) 0 +
          ((partialRel A R I I).obj Kx).d 0 (0 + 1) yx = 0 at h2
        rw [map_zero] at h2
        exact (zero_add _).symm.trans h2
      have htw := chain_d_of_extend R (twistedChains A R I I Kx) (chainShift A) 0 (0 + 1)
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) hN rfl _ hdy
      obtain ⟨t⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab Finset.univ R
      have hbx : (sliceChains A R I Kx).d (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
          ((ComplexShape.down ℕ).next (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))) bx = 0 := by
        rw [down_next]
        exact slice_cycle_of A R I Kx _ t bx htw
      obtain ⟨zc, hzc, hzccls⟩ := Stokes.ext_inv_cls (twistedChains A R I I Kx) (chainShift A) _
        hN _ (DiagPoint.map_cycle _ _ (sliceChainMap A R I Kx) bx hbx)
      have hPI : PI A R I I Kx ((((partialRel A R I I).obj Kx).homologyπ 0) zc) =
          (HA.resH (partialAbs A R I I) 0 K Kx hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z) := by
        refine (Stokes.map_pi0 ((partialIncl A R I I).app Kx) zc).trans ?_
        refine Eq.trans (congrArg _ (?_ : HomologicalComplex.cyclesMap
            ((partialIncl A R I I).app Kx) 0 zc = zx)) (Stokes.map_pi0 _ z).symm
        apply Stokes.iCycles0_inj
        refine (Stokes.map_cycle0 _ _).trans ?_
        refine (congrArg _ hzc).trans ?_
        refine (partialIncl_apply A R I I Kx 0 _).trans ?_
        exact hzx.symm
      have hm : ((twistedChains A R I I Kx).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap A R I Kx) _).hom
            (DiagPoint.cls _ _ bx hbx)) =
          (((partialRel A R I I).obj Kx).homologyπ 0) zc := by
        refine (congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap A R I Kx) bx hbx
          (DiagPoint.map_cycle _ _ _ bx hbx))).trans ?_
        exact hzccls
      have hval : (valueAt O ∅ K x hx).hom s =
          (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
            (θd I x ((((partialRel A R I I).obj Kx).homologyπ 0) zc)) := by
        rw [hsv, ← hPI]
        exact hρint I x hxb _
      have hd := hdesc I x y p hy hN (DiagPoint.cls _ _ bx hbx) w v
      rw [hm, ← hval] at hd
      let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I Kx) (obsCross A R u I w v) ≫
        toPoint (sliceSupport A I Kx) (y, 0) (slice_point_mem A I Kx x rfl y p)
      have hfx := ConcreteCategory.congr_hom (congrArg
        (fun g => g.f (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
        (restrict_point A R I K Kx hxK (obsCross A R u I w v) (y, 0)
          (slice_point_mem A I K x hx y p) (slice_point_mem A I Kx x rfl y p))) b
      have hcyc := DiagPoint.map_cycle _ _ fx bx hbx
      refine (homologyπ_eq_cls R _ _ ζ (fx.f _ bx) hcyc (hζ.trans hfx.symm)).trans ?_
      refine Eq.trans (DiagPoint.map_cls _ _ fx bx hbx hcyc).symm ?_
      exact hd
    · intro I K N M hN hM z a b hz x hx s y p hMe w v ζ a' haa' hζ
      subst hMe
      obtain rfl : a = a' := eq_of_heq haa'
      have hxb : x ∈ A.boundary :=
        (A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) p).1 y.property
      have hxK : (⟨{x}, isCompact_singleton⟩ : KSet X).1 ⊆ K.1 := Set.singleton_subset_iff.2 hx
      let Kx : KSet X := ⟨{x}, isCompact_singleton⟩
      let x' : ↥A.boundary := ⟨x, hxb⟩
      let K' : KSet ↥A.boundary := ⟨{x'}, isCompact_singleton⟩
      have hKK : ∀ z : ↥A.boundary, z ∈ K'.1 ↔ z.val ∈ Kx.1 := hK_point A x hxb
      have hKK' : ∀ z ∈ K'.1, z.val ∈ K.1 := fun z hz' => hxK ((hKK z).1 hz')
      let y2 : (BdStalk.dA A).Regular I := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      have p2 : GA.Foot (BdStalk.dA A).transitions ∅ I y2.val ((BdStalk.dA A).base x') :=
        (GA.foot_boundary_iff A (I := ∅) (J := I) ⟨y.val.val, y.property⟩
          ((BdStalk.dA A).base x')).mpr p
      have hy2 : y2.val ∉ (BdStalk.dA A).charts.bd I := fun h => h
      have hsv : (valueAt O ∅ K x hx).hom s =
          ρ I x ((HA.resH (partialAbs A R I I) 0 K Kx hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z)) := hvalue I K x hx _
      let zx := HomologicalComplex.cyclesMap ((partialAbs A R I I).res K Kx hxK) 0 z
      let zP := HomologicalComplex.cyclesMap (BdStalk.psi A R I I Kx K' hKK) 0 zx
      let ca := (Stokes.swapFix A R I K K' hKK').f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) a
      have hdeg : GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I) =
          GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) := by
        rw [show GA.regDim (BdStalk.dA A) I = GA.regDim A I - 1 from
          regDim_boundaryAtlas A _ I]
        rfl
      have hN2 : (chainIndex (chainShift (BdStalk.dA A))).f
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
        have h1 : chainShift A - ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) =
          1 := hM
        have h2 := chainShift_dA A
        change chainShift (BdStalk.dA A) - ((_ : ℕ) : ℤ) = 0
        omega
      have hzP : ((partialRel (BdStalk.dA A) R I I).obj K').iCycles 0 zP =
          ((twistedChains (BdStalk.dA A) R I I K').extendXIso
            (chainIndex (chainShift (BdStalk.dA A))) hN2).inv.hom
          (((sliceChainMap (BdStalk.dA A) R I K').f
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ca) := by
        have h1 : ((partialAbs A R I I).obj Kx).iCycles 0 zx =
            ((((boundaryK A R I I).res K Kx hxK).f (0 + 1)
              (((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
                (((boundarySliceChainMap A R I K).f _).hom a)),
              ((partialRel A R I I).res K Kx hxK).f 0
                (((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hN).inv.hom
                  (((sliceChainMap A R I K).f _).hom b))) :
              ((boundaryK A R I I).obj Kx).X (0 + 1) × ((partialRel A R I I).obj Kx).X 0) := by
          refine (Stokes.map_cycle0 _ _).trans ?_
          refine (congrArg _ hz).trans ?_
          exact partialAbs_res_apply A R I I K Kx hxK 0 _ _
        refine (Stokes.map_cycle0 _ _).trans ?_
        refine (congrArg _ h1).trans ?_
        refine (BdStalk.psi_apply A R I I Kx K' hKK 0 _ _).trans ?_
        rw [Int.negOnePow_zero, Units.val_one, one_smul]
        refine (congrArg _ (extendMap_apply R (boundaryRestrict A R I I K Kx hxK) _ (0 + 1) _ hM
          _)).trans ?_
        refine (Stokes.shF_inv A R I Kx K' hKK _ hM hN2 _).trans (congrArg _ ?_)
        exact (ConcreteCategory.congr_hom (congrArg (fun g => g.f _)
          (Stokes.swapFix_square A R I K Kx K' hxK hKK hKK')) a).symm
      have hdz : ((partialRel (BdStalk.dA A) R I I).obj K').d 0 (0 + 1)
          (((partialRel (BdStalk.dA A) R I I).obj K').iCycles 0 zP) = 0 :=
        ConcreteCategory.congr_hom
          (((partialRel (BdStalk.dA A) R I I).obj K').iCycles_d 0 (0 + 1)) zP
      rw [hzP] at hdz
      have htw := chain_d_of_extend R (twistedChains (BdStalk.dA A) R I I K')
        (chainShift (BdStalk.dA A)) 0 (0 + 1) _ hN2 rfl _ hdz
      obtain ⟨t⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free (BdStalk.dA A).lab
        Finset.univ R
      have hca : (sliceChains (BdStalk.dA A) R I K').d
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
          ((ComplexShape.down ℕ).next (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
          ca = 0 := by
        rw [down_next]
        exact slice_cycle_of (BdStalk.dA A) R I K' _ t ca htw
      obtain ⟨zc, hzc, hzccls⟩ := Stokes.ext_inv_cls (twistedChains (BdStalk.dA A) R I I K')
        (chainShift (BdStalk.dA A)) _ hN2 _
        (DiagPoint.map_cycle _ _ (sliceChainMap (BdStalk.dA A) R I K') ca hca)
      have hzcP : zc = zP := Stokes.iCycles0_inj _ (hzc.trans hzP.symm)
      have hm : ((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
            (chainIndex (chainShift (BdStalk.dA A))) hN2).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap (BdStalk.dA A) R I K') _).hom
            (DiagPoint.cls _ _ ca hca)) =
          HP A R I I Kx K' hKK ((HA.resH (partialAbs A R I I) 0 K Kx hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z)) := by
        refine (congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap (BdStalk.dA A) R I K') ca hca
          (DiagPoint.map_cycle _ _ _ ca hca))).trans ?_
        refine hzccls.trans ?_
        rw [hzcP]
        have h1 : (HA.resH (partialAbs A R I I) 0 K Kx hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z) =
            (((partialAbs A R I I).obj Kx).homologyπ 0) zx := Stokes.map_pi0 _ z
        exact ((congrArg (HP A R I I Kx K' hKK) h1).trans (Stokes.map_pi0 _ zx)).symm
      have hdb : ∀ (m : ℕ) (hm' : m = GA.regDim (BdStalk.dA A) I +
            GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
          (hN3 : (chainIndex (chainShift (BdStalk.dA A))).f m = 0)
          (c : (sliceChains (BdStalk.dA A) R I K').homology m),
          (HomologicalComplex.homologyMap
              (evalChains (BdStalk.dA A).lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K')
                  (obsCross (BdStalk.dA A) R ub I w v) ≫
                toPoint (sliceSupport (BdStalk.dA A) I K') (y2, 0)
                  (slice_point_mem (BdStalk.dA A) I K' x' rfl y2 p2)) m).hom c =
            castPt R (y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) hm'.symm
              (HA.pointCross R ub.leibniz y2 (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
                (GA.regDim (BdStalk.dA A) I) (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
                ((eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y2 hy2 R)).hom
                  (eb I x' y2 p2
                    ((HA.aroundStalkMap (vanishingIncl Obd
                        (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {x'}).hom
                      (θB I x'
                        (((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
                            (chainIndex (chainShift (BdStalk.dA A))) hN3).inv.hom
                          ((HomologicalComplex.homologyMap
                            (sliceChainMap (BdStalk.dA A) R I K') m).hom c)))) w) ⊗ₜ[R] v)) := by
        intro m hm' hN3 c
        subst hm'
        exact hdescB I x' y2 p2 hy2 hN3 c w v
      have h3 := hdb _ hdeg.symm hN2 (DiagPoint.cls _ _ ca hca)
      have hτρ : (HA.aroundStalkMap (vanishingIncl Obd
            (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {x'}).hom
          (θB I x' (HP A R I I Kx K' hKK ((HA.resH (partialAbs A R I I) 0 K Kx hxK).hom
            ((((partialAbs A R I I).obj K).homologyπ 0).hom z)))) =
          τ x' ((valueAt O ∅ K x hx).hom s) := by
        rw [hsv]
        exact (hρbd I x hxb _).symm
      have hreg : GA.regDim A I - 1 = GA.regDim (BdStalk.dA A) I :=
        (regDim_boundaryAtlas A _ I).symm
      have hbv := Stokes.boundary_value A R I O Obd e eb τ hτ x hxb y2 p2 hy2 y.property p
        ((valueAt O ∅ K x hx).hom s) w
      rw [hm, hτρ, hbv] at h3
      have hcross := Stokes.pointCross_castPt' (R := R) ub.leibniz y2
        (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)) hreg
        (n := GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
        (HA.pointMap R y y2 (GA.regDim A I - 1)
          (edgeSwapMap A (GA.boundaryRestrictionValid A) I) (edgeSwap_mapsTo A _ I y)
          ((eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
            (e I x y.val p ((valueAt O ∅ K x hx).hom s) w))) v
      have h4 := h3.trans ((congrArg (castPt R _ _) hcross).trans
        (Stokes.castPt_castPt _ _ _ _))
      have hq : (y, (0 : GA.E A.lab (Finset.univ \ I))) ∈ boundarySliceSupport A I K :=
        boundarySlice_point_mem A I K x hx y p
      have hq' : Stokes.swapMap A I (y, 0) ∈ sliceSupport (BdStalk.dA A) I K' :=
        slice_point_mem (BdStalk.dA A) I K' x' rfl y2 p2
      have hmaps := swap_mapsTo_point A I (y, (0 : GA.E A.lab (Finset.univ \ I)))
      apply swap_homology_injective A R I (y, 0) _ hmaps
      refine (swap_push A R I K K' hKK' (obsCross A R u I w v) (y, 0) hq hq' hmaps _ a ca rfl
        hca ζ hζ).trans ?_
      refine h4.trans ?_
      exact (swap_cross A R I u.leibniz y y2 rfl (GA.regDim A I - 1)
        (GA.dimE A.lab (Finset.univ \ I)) (edgeSwap_mapsTo A _ I y) hmaps _ _).symm
  have huniq : ∀ j' : HA.KArrow (HA.degreeZero (virtualAbs A R hU)) (orientationComplex O ∅),
      IsAbsoluteOrientationIdentification A R hU O u e j' → j' = j := by
    intro j' hj'
    have hpoint : ∀ (y : X) (z : ((virtualAbs A R hU).obj ⟨{y}, isCompact_singleton⟩).homology 0),
        (zerothMap j' ⟨{y}, isCompact_singleton⟩).hom z =
          (zerothMap j ⟨{y}, isCompact_singleton⟩).hom z := by
      intro y z
      apply (valueAt_bijective O y).1
      obtain ⟨I, hyI⟩ := hUc.cover y
      have hyS : y ∉ outsideFoot A I I := fun hm => hm ⟨hyI, hyI⟩
      have hco := around_coeffInclusion_bijective O (hsub I) (hclosed I) y hyS
      let Ky : KSet X := ⟨{y}, isCompact_singleton⟩
      let Hv := HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R hU Ky) I) 0
      have hHv : ∀ z', Hv.hom z' = (φ.app (op Ky)).hom
          ((HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom
            ((zerothMap (loc I I (Finset.Subset.refl I)) Ky).hom z')) :=
        fun z' => (hvertex I Ky z').symm
      have hHbij : Function.Bijective Hv.hom := by
        have e1 : ⇑Hv.hom = (fun a => (φ.app (op Ky)).hom a) ∘
            (HA.aroundStalkMap (coeffInclusion O (hsub I)) {y}).hom ∘
            (zerothMap (loc I I (Finset.Subset.refl I)) Ky).hom := funext hHv
        rw [e1]
        exact (ConcreteCategory.bijective_of_isIso (φ.app (op Ky))).comp
          (hco.comp (hzr I I _ _))
      obtain ⟨z', hz'⟩ := hHbij.2 z
      rw [← hz']
      have hres1 : (HA.resH (partialAbs A R I I) 0 Ky Ky (Set.singleton_subset_iff.2 rfl)).hom z' =
          z' := by
        unfold HA.resH
        rw [(partialAbs A R I I).res_id, HomologicalComplex.homologyMap_id]
        rfl
      have hj : (valueAt O ∅ Ky y rfl).hom ((zerothMap j Ky).hom (Hv.hom z')) = ρ I y z' :=
        (hvalue I Ky y rfl z').trans (congrArg (ρ I y) hres1)
      refine Eq.trans ?_ hj.symm
      by_cases hyb : y ∈ A.boundary
      swap
      · have hb0 : ∀ q, Subsingleton (((boundaryK A R I I).obj Ky).X q) := fun q =>
          boundaryK_subsingleton A R I I Ky (fun z hz'' => by
            rw [Set.mem_singleton_iff.1 hz'']
            exact hyb) q
        have hPIb := PI_bijective A R I I Ky hb0
        have hyS' : y ∉ outsideFoot A I I ∪ A.boundary := fun hm => hm.elim hyS hyb
        have hι := DiagPoint.vanishing_stalk_bijective R O (outsideFoot A I I ∪ A.boundary)
          ((hclosed I).union A.boundary_closed) y hyS'
        obtain ⟨w0, hw0⟩ := hPIb.2 z'
        let θ' : ((partialRel A R I I).obj Ky).homology 0 ≃ₗ[R]
            HA.openStalk (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) y :=
          (LinearEquiv.ofBijective _ hPIb).trans ((LinearEquiv.ofBijective Hv.hom hHbij).trans
            ((LinearEquiv.ofBijective (zerothMap j' Ky).hom (hj'.1 _)).trans
              ((LinearEquiv.ofBijective _ (valueAt_bijective O y)).trans
                (LinearEquiv.ofBijective _ hι).symm)))
        have hθval : ∀ m, (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary))
              {y}).hom (θ' m) =
            (valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom (Hv.hom (PI A R I I Ky m))) :=
          fun m => (LinearEquiv.ofBijective _ hι).apply_symm_apply _
        have hθ' : ∀ m, (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary))
              {y}).hom (θ' m) =
            (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {y}).hom
              (θd I y m) := by
          intro m
          obtain ⟨m0, hm0⟩ := ((ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved
            X ι d A R hU hlo I I (Finset.Subset.refl I) y).1 ⟨hyI, hyI⟩).2 m
          rw [← hm0]
          refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.proved X ι d A R hU O hlo
            u e he I I (Finset.Subset.refl I) y ⟨hyI, hyI⟩ (θd I y) θ' (hdesc I y) ?_ m0
          intro y' p hy hN c w v
          rw [hθval]
          obtain ⟨b, hb, rfl⟩ := DiagPoint.cls_surj _ _ c
          obtain ⟨zc, hzc, hzccls⟩ := Stokes.ext_inv_cls (twistedChains A R I I Ky)
            (chainShift A) _ hN _ (DiagPoint.map_cycle _ _ (sliceChainMap A R I Ky) b hb)
          let zy := HomologicalComplex.cyclesMap ((partialIncl A R I I).app Ky) 0 zc
          have hzy : ((partialAbs A R I I).obj Ky).iCycles 0 zy =
              ((0, ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hN).inv.hom
                (((sliceChainMap A R I Ky).f _).hom b)) :
                ((boundaryK A R I I).obj Ky).X (0 + 1) × ((partialRel A R I I).obj Ky).X 0) := by
            refine (Stokes.map_cycle0 _ _).trans ?_
            refine (congrArg _ hzc).trans ?_
            exact partialIncl_apply A R I I Ky 0 _
          have hm1 : ((twistedChains A R I I Ky).extendHomologyIso (chainIndex (chainShift A))
                hN).inv.hom
              ((HomologicalComplex.homologyMap (sliceChainMap A R I Ky) _).hom
                (DiagPoint.cls _ _ b hb)) =
              (((partialRel A R I I).obj Ky).homologyπ 0) zc := by
            refine (congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap A R I Ky) b hb
              (DiagPoint.map_cycle _ _ _ b hb))).trans ?_
            exact hzccls
          have hs : PI A R I I Ky ((((partialRel A R I I).obj Ky).homologyπ 0) zc) =
              (((partialAbs A R I I).obj Ky).homologyπ 0) zy := Stokes.map_pi0 _ zc
          rw [hm1, hs]
          let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I Ky)
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport A I Ky) (y', 0) (slice_point_mem A I Ky y rfl y' p)
          have hcyc := DiagPoint.map_cycle _ _ fx b hb
          obtain ⟨ζ, hζ⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
            (slicePair A R I y') _ (fx.f _ b) hcyc
          have hcl := hj'.2.1 I Ky _ hN zy 0 b hzy y rfl y' p hy rfl w v ζ b HEq.rfl hζ
          refine (DiagPoint.map_cls _ _ fx b hb hcyc).trans ?_
          exact (homologyπ_eq_cls R _ _ ζ _ hcyc hζ).symm.trans hcl
        calc (valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom (Hv.hom z'))
            = (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {y}).hom
                (θ' w0) := by rw [hθval, hw0]
          _ = (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {y}).hom
                (θd I y w0) := hθ' w0
          _ = ρ I y z' := by rw [← hρint I y hyb w0, hw0]
      · let y0 : ↥A.boundary := ⟨y, hyb⟩
        let K' : KSet ↥A.boundary := ⟨{y0}, isCompact_singleton⟩
        have hKK : ∀ z : ↥A.boundary, z ∈ K'.1 ↔ z.val ∈ Ky.1 := hK_point A y hyb
        have hKK' : ∀ z ∈ K'.1, z.val ∈ Ky.1 := fun z hz'' => (hKK z).1 hz''
        have h1 : Subsingleton (((partialRel A R I I).obj Ky).homology (0 + 1)) :=
          (hP I I (Finset.Subset.refl I)).1.2.1 y (0 + 1) (by norm_num)
        have hHP : Function.Bijective (HP A R I I Ky K' hKK) :=
          BdStalk.psi_bijective A R I I Ky K' hKK
            ((ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d A R hU hlo I I
              (Finset.Subset.refl I) y).2 (Or.inr hyb)) h1
        have hreg0 : y0 ∈ (BdStalk.dA A).regularImage I :=
          (BdStalk.dA_regularImage_iff A I y0).mpr hyI
        have hnot : y0 ∉ outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary := by
          rintro (h | h)
          · exact h ⟨hreg0, hreg0⟩
          · exact h
        have hcl0 : IsClosed (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary) :=
          ((((BdStalk.dA A).regularImage_open I).inter
            ((BdStalk.dA A).regularImage_open I)).isClosed_compl).union (BdStalk.dA A).boundary_closed
        have hι := DiagPoint.vanishing_stalk_bijective R Obd
          (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary) hcl0 y0 hnot
        let θ'' : ((partialRel (BdStalk.dA A) R I I).obj K').homology 0 ≃ₗ[R]
            HA.openStalk (vanishingOpen Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) y0 :=
          (LinearEquiv.ofBijective _ hHP).symm.trans ((LinearEquiv.ofBijective Hv.hom hHbij).trans
            ((LinearEquiv.ofBijective (zerothMap j' Ky).hom (hj'.1 _)).trans
              ((LinearEquiv.ofBijective _ (valueAt_bijective O y)).trans
                ((τ y0).trans (LinearEquiv.ofBijective _ hι).symm))))
        have hθval : ∀ m, (HA.aroundStalkMap (vanishingIncl Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y0}).hom (θ'' m) =
            τ y0 ((valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom
              (Hv.hom ((LinearEquiv.ofBijective _ hHP).symm m)))) :=
          fun m => (LinearEquiv.ofBijective _ hι).apply_symm_apply _
        have hθ'' : ∀ m, (HA.aroundStalkMap (vanishingIncl Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y0}).hom (θ'' m) =
            (HA.aroundStalkMap (vanishingIncl Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {y0}).hom
              (θB I y0 m) := by
          intro m
          obtain ⟨m0, hm0⟩ := ((ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved
            ↥A.boundary ι (d - 1) (BdStalk.dA A) R hU (BdStalk.dA_locallyOrientable A hlo) I I
            (Finset.Subset.refl I) y0).1 ⟨hreg0, hreg0⟩).2 m
          rw [← hm0]
          refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.proved ↥A.boundary ι
            (d - 1) (BdStalk.dA A) R hU Obd (BdStalk.dA_locallyOrientable A hlo) ub eb heb I I
            (Finset.Subset.refl I) y0 ⟨hreg0, hreg0⟩ (θB I y0) θ'' (hdescB I y0) ?_ m0
          intro y2 p2 hy2 hN2 c w v
          rw [hθval]
          have hb2 : y2.val.val ∈ A.charts.bd I := y2.val.property
          let y3 : GA.BoundaryRegular A I := ⟨⟨y2.val.val, y2.property⟩, hb2⟩
          have p3 : GA.Foot A.transitions ∅ I y3.val.val (A.base y) :=
            (GA.foot_boundary_iff A (I := ∅) (J := I) y2.val ((BdStalk.dA A).base y0)).mp p2
          have hdeg : GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I) =
              GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) := by
            rw [show GA.regDim (BdStalk.dA A) I = GA.regDim A I - 1 from
              regDim_boundaryAtlas A _ I]
            rfl
          have hreg : GA.regDim A I - 1 = GA.regDim (BdStalk.dA A) I :=
            (regDim_boundaryAtlas A _ I).symm
          have claim : ∀ (n : ℕ) (hn : n = GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
              (hN3 : (chainIndex (chainShift (BdStalk.dA A))).f n = 0)
              (c : (sliceChains (BdStalk.dA A) R I K').homology n),
              (HomologicalComplex.homologyMap
                  (evalChains (BdStalk.dA A).lab Finset.univ _
                      (sliceChainAct (BdStalk.dA A) R I K')
                      (obsCross (BdStalk.dA A) R ub I w v) ≫
                    toPoint (sliceSupport (BdStalk.dA A) I K') (y2, 0)
                      (slice_point_mem (BdStalk.dA A) I K' y0 rfl y2 p2)) n).hom c =
                castPt R (y2, (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))) hn.symm
                  (HA.pointCross R ub.leibniz y2 (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
                    (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))
                    (HA.pointMap R y3 y2 (GA.regDim A I - 1)
                      (edgeSwapMap A (GA.boundaryRestrictionValid A) I) (edgeSwap_mapsTo A _ I y3)
                      ((eqToHom (GA.chartLine_of_bd A I y3.val y3.property R)).hom
                        (e I y y3.val p3 ((valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom
                          (Hv.hom ((LinearEquiv.ofBijective _ hHP).symm
                            (((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
                                (chainIndex (chainShift (BdStalk.dA A))) hN3).inv.hom
                              ((HomologicalComplex.homologyMap
                                (sliceChainMap (BdStalk.dA A) R I K') n).hom c)))))) w))
                      ⊗ₜ[R] v)) := by
            intro n hn
            subst hn
            intro hN3 c
            obtain ⟨ca, hca, rfl⟩ := DiagPoint.cls_surj _ _ c
            have hN1 : (chainIndex (chainShift A)).f
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 0 + 1 := by
              have h1 : chainShift (BdStalk.dA A) -
                  ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0 := hN3
              have h2 := chainShift_dA A
              change chainShift A - ((_ : ℕ) : ℤ) = 0 + 1
              omega
            have hN0 : (chainIndex (chainShift A)).f
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1) = 0 := by
              have h1 : chainShift A -
                  ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0 + 1 := hN1
              change chainShift A -
                ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1 : ℕ) : ℤ) = 0
              push_cast at h1 ⊢
              omega
            have hca' := hca
            rw [down_next] at hca'
            let a := (swapBack A R I Ky K' hKK).f
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) ca
            have hswap : (Stokes.swapFix A R I Ky K' hKK').f
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) a = ca :=
              swapFix_swapBack A R I Ky K' hKK hKK' _ ca
            have da : (boundarySliceChains A R I Ky).d
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) - 1) a = 0 := by
              refine (ConcreteCategory.congr_hom ((swapBack A R I Ky K' hKK).comm _ _) ca).trans ?_
              change (swapBack A R I Ky K' hKK).f _ ((sliceChains (BdStalk.dA A) R I K').d _ _ ca) = 0
              rw [hca', map_zero]
            let xbd := ((boundaryChains A R I I Ky).extendXIso (chainIndex (chainShift A))
              hN1).inv.hom (((boundarySliceChainMap A R I Ky).f _).hom a)
            have hdx : ((boundaryK A R I I).obj Ky).d (0 + 1) (0 + 1 + 1) xbd = 0 := by
              refine Stokes.extend_d_zero (boundaryChains A R I I Ky) (chainShift A) (0 + 1)
                (0 + 1 + 1) _ hN1 rfl _ ?_
              refine (ConcreteCategory.congr_hom ((boundarySliceChainMap A R I Ky).comm _ _)
                a).trans ?_
              change (boundarySliceChainMap A R I Ky).f _
                ((boundarySliceChains A R I Ky).d _ _ a) = 0
              rw [da, map_zero]
            have hu : ((boundaryArrow A R I I).app Ky).f (0 + 1) xbd =
                ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hN1).inv.hom
                  (((sliceChainMap A R I Ky).f _).hom ((Stokes.jfix A R I Ky).f _ a)) := by
              refine (extendMap_apply R (boundaryChainIncl A R I I Ky) _ _ _ hN1 _).trans
                (congrArg _ ?_)
              exact (ConcreteCategory.congr_hom (congrArg (fun g => g.f _)
                (Stokes.jfix_square A R I Ky)) a).symm
            have jcyc := DiagPoint.map_cycle _ _ (Stokes.jfix A R I Ky) a
              (by rw [down_next]; exact da)
            have htriv : Subsingleton ((twistedChains A R I I Ky).homology
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))) :=
              @Equiv.subsingleton _ _ ((twistedChains A R I I Ky).extendHomologyIso
                (chainIndex (chainShift A)) hN1).toLinearEquiv.symm.toEquiv h1
            have hcls : DiagPoint.cls (sliceChains A R I Ky) _ _ jcyc = 0 := by
              have hq : QuasiIso (sliceChainMap A R I Ky) :=
                ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d A R) hU hlo I Ky).1
              have hiso : IsIso (HomologicalComplex.homologyMap (sliceChainMap A R I Ky)
                  (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))) :=
                (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hq.quasiIsoAt _)
              apply ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
              exact htriv.elim _ _
            obtain ⟨b0, hb0⟩ := (DiagPoint.cls_eq_zero _ _ _ jcyc).1 hcls
            let yrel := ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A))
              hN0).inv.hom (((sliceChainMap A R I Ky).f _).hom (-b0))
            have hdy : ((partialRel A R I I).obj Ky).d 0 (0 + 1) yrel =
                -((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hN1).inv.hom
                  (((sliceChainMap A R I Ky).f _).hom ((Stokes.jfix A R I Ky).f _ a)) := by
              have h5 : (twistedChains A R I I Ky).d _
                  (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
                  ((sliceChainMap A R I Ky).f _ (-b0)) =
                  -(sliceChainMap A R I Ky).f _ ((Stokes.jfix A R I Ky).f _ a) := by
                refine (ConcreteCategory.congr_hom ((sliceChainMap A R I Ky).comm _ _)
                  (-b0)).trans ?_
                change (sliceChainMap A R I Ky).f _ ((sliceChains A R I Ky).d _ _ (-b0)) = _
                rw [map_neg, hb0, map_neg]
              change ((twistedChains A R I I Ky).extend (chainIndex (chainShift A))).d 0 (0 + 1)
                yrel = _
              rw [(twistedChains A R I I Ky).extend_d_eq (chainIndex (chainShift A)) hN0 hN1]
              simp only [ModuleCat.comp_apply]
              rw [show ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A))
                    hN0).hom yrel = (sliceChainMap A R I Ky).f _ (-b0) from
                  ((twistedChains A R I I Ky).extendXIso (chainIndex (chainShift A))
                    hN0).inv_hom_id_apply _, h5, map_neg]
            have dz : ((partialAbs A R I I).obj Ky).d 0 (0 + 1)
                ((xbd, yrel) : ((boundaryK A R I I).obj Ky).X (0 + 1) ×
                  ((partialRel A R I I).obj Ky).X 0) = 0 := by
              refine (partialAbs_d A R I I Ky 0 xbd yrel).trans (Prod.ext ?_ ?_)
              · change -(((boundaryK A R I I).obj Ky).d (0 + 1) (0 + 1 + 1) xbd) = 0
                rw [hdx, neg_zero]
              · change ((boundaryArrow A R I I).app Ky).f (0 + 1) xbd +
                  ((partialRel A R I I).obj Ky).d 0 (0 + 1) yrel = 0
                rw [hu, hdy]
                exact add_neg_cancel _
            obtain ⟨zP0, hzP0⟩ := Stokes.exists_cycle0 ((partialAbs A R I I).obj Ky) _ dz
            have hxm : HP A R I I Ky K' hKK ((((partialAbs A R I I).obj Ky).homologyπ 0) zP0) =
                ((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
                    (chainIndex (chainShift (BdStalk.dA A))) hN3).inv.hom
                  ((HomologicalComplex.homologyMap (sliceChainMap (BdStalk.dA A) R I K') _).hom
                    (DiagPoint.cls _ _ ca hca)) := by
              let zP := HomologicalComplex.cyclesMap (BdStalk.psi A R I I Ky K' hKK) 0 zP0
              have hzP : ((partialRel (BdStalk.dA A) R I I).obj K').iCycles 0 zP =
                  ((twistedChains (BdStalk.dA A) R I I K').extendXIso
                    (chainIndex (chainShift (BdStalk.dA A))) hN3).inv.hom
                  (((sliceChainMap (BdStalk.dA A) R I K').f _).hom ca) := by
                refine (Stokes.map_cycle0 _ _).trans ?_
                refine (congrArg _ hzP0).trans ?_
                refine (BdStalk.psi_apply A R I I Ky K' hKK 0 _ _).trans ?_
                rw [Int.negOnePow_zero, Units.val_one, one_smul]
                refine (Stokes.shF_inv A R I Ky K' hKK _ hN1 hN3 _).trans (congrArg _ ?_)
                have h6 := ConcreteCategory.congr_hom (congrArg (fun g => g.f _)
                  (swap_square A R I Ky K' hKK hKK')) a
                refine h6.symm.trans ?_
                change (sliceChainMap (BdStalk.dA A) R I K').f _
                  ((Stokes.swapFix A R I Ky K' hKK').f _ a) = _
                rw [hswap]
              obtain ⟨zc, hzc, hzccls⟩ := Stokes.ext_inv_cls
                (twistedChains (BdStalk.dA A) R I I K') (chainShift (BdStalk.dA A)) _ hN3 _
                (DiagPoint.map_cycle _ _ (sliceChainMap (BdStalk.dA A) R I K') ca hca)
              have hzcP : zc = zP := Stokes.iCycles0_inj _ (hzc.trans hzP.symm)
              symm
              refine (congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap (BdStalk.dA A) R I K') ca
                hca (DiagPoint.map_cycle _ _ _ ca hca))).trans ?_
              refine hzccls.trans ?_
              rw [hzcP]
              exact (Stokes.map_pi0 _ zP0).symm
            have hinv : (LinearEquiv.ofBijective _ hHP).symm
                (((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
                    (chainIndex (chainShift (BdStalk.dA A))) hN3).inv.hom
                  ((HomologicalComplex.homologyMap (sliceChainMap (BdStalk.dA A) R I K') _).hom
                    (DiagPoint.cls _ _ ca hca))) =
                (((partialAbs A R I I).obj Ky).homologyπ 0) zP0 := by
              rw [LinearEquiv.symm_apply_eq]
              exact hxm.symm
            rw [hinv]
            let fx := evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I Ky)
                (obsCross A R u I w v) ≫
              toPoint (boundarySliceSupport A I Ky) (y3, 0)
                (boundarySlice_point_mem A I Ky y rfl y3 p3)
            have hcyc := DiagPoint.map_cycle _ _ fx a (by rw [down_next]; exact da)
            obtain ⟨ζ, hζ⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
              (boundarySlicePair A R I y3) _ (fx.f _ a) hcyc
            have hcl := hj'.2.2 I Ky _ _ hN0 hN1 zP0 a (-b0) hzP0 y rfl y3 p3 rfl w v ζ a
              HEq.rfl hζ
            have hq' : Stokes.swapMap A I (y3, 0) ∈ sliceSupport (BdStalk.dA A) I K' :=
              slice_point_mem (BdStalk.dA A) I K' y0 rfl y2 p2
            have hmaps := swap_mapsTo_point A I (y3, (0 : GA.E A.lab (Finset.univ \ I)))
            have hpush := swap_push A R I Ky K' hKK' (obsCross A R u I w v) (y3, 0)
              (boundarySlice_point_mem A I Ky y rfl y3 p3) hq' hmaps _ a ca hswap hca ζ hζ
            refine hpush.symm.trans ?_
            refine (congrArg _ hcl).trans ?_
            exact swap_cross A R I u.leibniz y3 y2 rfl (GA.regDim A I - 1)
              (GA.dimE A.lab (Finset.univ \ I)) (edgeSwap_mapsTo A _ I y3) hmaps _ _
          refine (claim _ hdeg hN2 c).trans ?_
          have hbv := Stokes.boundary_value A R I O Obd e eb τ hτ y hyb y2 p2 hy2 hb2 p3
            ((valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom
              (Hv.hom ((LinearEquiv.ofBijective _ hHP).symm
                (((twistedChains (BdStalk.dA A) R I I K').extendHomologyIso
                    (chainIndex (chainShift (BdStalk.dA A))) hN2).inv.hom
                  ((HomologicalComplex.homologyMap
                    (sliceChainMap (BdStalk.dA A) R I K') _).hom c)))))) w
          refine Eq.trans ?_ (congrArg (fun t => HA.pointCross R ub.leibniz y2
            (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)) (GA.regDim (BdStalk.dA A) I)
            (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)) (t ⊗ₜ[R] v)) hbv.symm)
          exact (Stokes.pointCross_castPt' (R := R) ub.leibniz y2
            (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I)) hreg
            (n := GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)) _ v).symm
        show (valueAt O ∅ Ky y rfl).hom ((zerothMap j' Ky).hom (Hv.hom z')) = ρ I y z'
        apply (τ y0).injective
        have h7 := hθ'' (HP A R I I Ky K' hKK z')
        rw [hθval] at h7
        rw [show (LinearEquiv.ofBijective _ hHP).symm (HP A R I I Ky K' hKK z') = z' from
          (LinearEquiv.ofBijective _ hHP).symm_apply_apply z'] at h7
        exact h7.trans (hρbd I y hyb z').symm
    apply HA.KArrow.ext
    intro K
    have hzero : zerothMap j' K = zerothMap j K := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      rw [← sub_eq_zero]
      set t := (zerothMap j' K).hom s - (zerothMap j K).hom s with ht
      suffices hφt : (φ.app (op K)).hom t = 0 by
        have := congrArg (ψ.app (op K)).hom hφt
        rwa [hφψ, map_zero] at this
      apply ImplicitAtlas.Impl.Full.HA.PureStalkGluing.eq_zero_of_points
        (HA.homologyModuleK (HA.totalKDiagram (AbsoluteRelative.absK A R hU)) 0)
        (ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB.compactSheaf_H0 R _ hpure) K
      intro y hy
      have hyK : ({y} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hy
      have nat : ((HA.homologyModuleK (HA.totalKDiagram (AbsoluteRelative.absK A R hU)) 0).res K
            ⟨{y}, isCompact_singleton⟩ hyK).hom ((φ.app (op K)).hom t) =
          (φ.app (op ⟨{y}, isCompact_singleton⟩)).hom
            (((HA.alphaToCompact (vanishingOpen O ∅)).res K
              ⟨{y}, isCompact_singleton⟩ hyK).hom t) :=
        (ConcreteCategory.congr_hom (φ.naturality
          (homOfLE (show (⟨{y}, isCompact_singleton⟩ : KSet X) ≤ K from hyK)).op) t).symm
      refine nat.trans ?_
      have h0 : ((HA.alphaToCompact (vanishingOpen O ∅)).res K
          ⟨{y}, isCompact_singleton⟩ hyK).hom t = 0 := by
        have r : ∀ j'' : HA.KArrow (HA.degreeZero (virtualAbs A R hU)) (orientationComplex O ∅),
            ((HA.alphaToCompact (vanishingOpen O ∅)).res K
              ⟨{y}, isCompact_singleton⟩ hyK).hom ((zerothMap j'' K).hom s) =
            (zerothMap j'' ⟨{y}, isCompact_singleton⟩).hom
              ((HA.resH (virtualAbs A R hU) 0 K ⟨{y}, isCompact_singleton⟩ hyK).hom s) :=
          fun j'' => (ConcreteCategory.congr_hom
            (AbsoluteRelative.zerothMap_res j'' K ⟨{y}, isCompact_singleton⟩ hyK) s).symm
        rw [ht, map_sub, sub_eq_zero, r j', r j]
        exact hpoint y _
      rw [h0, map_zero]
    have e0 : ∀ j'' : HA.KArrow (HA.degreeZero (virtualAbs A R hU)) (orientationComplex O ∅),
        (j''.app K).f 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              (((virtualAbs A R hU).obj K).homology 0)).hom ≫
            zerothMap j'' K ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((orientationSections O ∅).obj K)).inv := by
      intro j''
      unfold zerothMap
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    have : (j'.app K).f 0 = (j.app K).f 0 := by
      rw [e0 j', e0 j, hzero]
    exact HomologicalComplex.from_single_hom_ext this
  refine ⟨fun _ _ => ⟨loc, j, hzr, hpred, hcr, fun I hsub' K z => ?_⟩, ⟨j, hpred, huniq⟩⟩
  rw [hzj]
  exact hψvertex I K z

end ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification
end
