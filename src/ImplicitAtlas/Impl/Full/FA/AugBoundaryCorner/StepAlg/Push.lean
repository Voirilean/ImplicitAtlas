import ImplicitAtlas.Specs.Full.FA.AugCornerStepParts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Support

/-!
Properties of `CornerStepParts.pushBdy` and the companion relative pushforward `relBdy` over
arbitrary compact sets: differentials, restriction, boundary arrow, composition, and vanishing
over points outside the lower stratum.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
  (flagShift_flagSumMap partialRel_eq_zero_of_supp)
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

section Push

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)

/-! ### Relative pushforward over arbitrary compact sets -/

def relBdyRaw (I J : Finset ι) :
    HA.singularPair R (supp (closedAtlas SA hv t) I J K0)ᶜ ⟶
      HA.singularPair R (supp (closedAtlas SA hv s) I J K1)ᶜ :=
  HA.pairMap R _ _ (inclStratum SA hv I J hts.le)
    (fun p hp hq => hp (pushBdy_supp SA hv hts K0 K1 hK I J p hq))

theorem relBdyRaw_equivariant (I J : Finset ι) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv t) R I J K0 g ≫ relBdyRaw SA hv R hts K0 K1 hK I J =
      relBdyRaw SA hv R hts K0 K1 hK I J ≫
        deformChainAct (closedAtlas SA hv s) R I J K1 g := by
  unfold relBdyRaw deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

def relBdyFix (I J : Finset ι) :
    twistedChains (closedAtlas SA hv t) R I J K0 ⟶
      twistedChains (closedAtlas SA hv s) R I J K1 :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv t) R I J K0)
    _ (deformChainAct (closedAtlas SA hv s) R I J K1)
    (relBdyRaw SA hv R hts K0 K1 hK I J) (relBdyRaw_equivariant SA hv R hts K0 K1 hK I J)

variable (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)

def relBdyVert (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m →ₗ[R]
      ((partialRel (closedAtlas SA hv s) R I J).obj K1).X m' :=
  regradeShift (fun i => ((relBdyFix SA hv R hts K0 K1 hK I J).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

def relBdy (h : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k) :
    ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q →ₗ[R]
      ((virtualRel (closedAtlas SA hv s) R h).obj K1).X q' :=
  flagShift _ _ k (fun I J _ m m' e => relBdyVert SA hv R hts K0 K1 hK k hk I J m m' e) q q' hq

/-! ### Differentials and transfers -/

theorem pushBdyVert_d (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
    (hm : m1 = m + 1) (x : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((boundaryK (closedAtlas SA hv s) R I J).obj K1).d m' m1'
        (pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e x) =
      pushBdyVert SA hv R hts K0 K1 hK k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv t) R I J).obj K0).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((pushBdyFix SA hv R hts K0 K1 hK I J).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem relBdyVert_d (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
    (hm : m1 = m + 1) (x : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((partialRel (closedAtlas SA hv s) R I J).obj K1).d m' m1'
        (relBdyVert SA hv R hts K0 K1 hK k hk I J m m' e x) =
      relBdyVert SA hv R hts K0 K1 hK k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv t) R I J).obj K0).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((relBdyFix SA hv R hts K0 K1 hK I J).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem pushBdyVert_transfer {I J I' J' : Finset ι} (x1 : I ⊆ I') (x2 : I' ⊆ J') (x3 : J' ⊆ J)
    (m m' : ℤ) (e : m' = m + k) (z : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((boundaryTransfer (closedAtlas SA hv s) R I J x1 x2 x3).app K1).f m'
        (pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e z) =
      pushBdyVert SA hv R hts K0 K1 hK k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv t) R I J x1 x2 x3).app K0).f m z) := by
  refine regradeShift_natural _ _
    (twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0)
    (boundaryChainTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1)
    (fun i y => ?_) _ _ _ _ _ z
  have e' : pushBdyFix SA hv R hts K0 K1 hK I J ≫
        boundaryChainTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1 =
      twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0 ≫
        pushBdyFix SA hv R hts K0 K1 hK I' J' := by
    unfold pushBdyFix twistedTransfer boundaryChainTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold pushBdyRaw boundaryRawTransfer rawTransfer
    erw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

theorem relBdyVert_transfer {I J I' J' : Finset ι} (x1 : I ⊆ I') (x2 : I' ⊆ J') (x3 : J' ⊆ J)
    (m m' : ℤ) (e : m' = m + k) (z : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((relTransfer (closedAtlas SA hv s) R I J x1 x2 x3).app K1).f m'
        (relBdyVert SA hv R hts K0 K1 hK k hk I J m m' e z) =
      relBdyVert SA hv R hts K0 K1 hK k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv t) R I J x1 x2 x3).app K0).f m z) := by
  refine regradeShift_natural _ _
    (twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0)
    (twistedTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1)
    (fun i y => ?_) _ _ _ _ _ z
  have e' : relBdyFix SA hv R hts K0 K1 hK I J ≫
        twistedTransfer (closedAtlas SA hv s) R I J x1 x2 x3 K1 =
      twistedTransfer (closedAtlas SA hv t) R I J x1 x2 x3 K0 ≫
        relBdyFix SA hv R hts K0 K1 hK I' J' := by
    unfold relBdyFix twistedTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold relBdyRaw rawTransfer
    erw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

variable (h : GA.UnitsAt SA.atlas.lab R)

theorem pushBdy_d (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    (((virtualBd (closedAtlas SA hv s) R h).obj K1).d q' (q' + 1)).hom
        (pushBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      pushBdy SA hv R hts K0 K1 hK k hk h (q + 1) (q' + 1) (by omega)
        ((((virtualRel (closedAtlas SA hv t) R h).obj K0).d q (q + 1)).hom x) := by
  change ((HA.totalDiagram _).d q' (q' + 1)).hom _ = _
  erw [HA.totalDiagram_d]
  refine (flagShift_flagD k _
    (fun I J _ m m' m1 m1' e e1 hm y => pushBdyVert_d SA hv R hts K0 K1 hK k hk I J m m' m1 m1'
      e e1 hm y)
    (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) q q' (q + 1) (q' + 1) hq rfl rfl x).trans ?_
  · change transitionWeight SA.atlas.lab R h J J' •
        ((boundaryTransfer (closedAtlas SA hv s) R I J x1 e' x2).app K1).f p'
          (pushBdyVert SA hv R hts K0 K1 hK k hk I J p p' ep y) =
      pushBdyVert SA hv R hts K0 K1 hK k hk I' J' p p' ep
        (transitionWeight SA.atlas.lab R h J J' •
          ((relTransfer (closedAtlas SA hv t) R I J x1 e' x2).app K0).f p y)
    rw [map_smul, pushBdyVert_transfer]
  · refine congrArg (pushBdy SA hv R hts K0 K1 hK k hk h (q + 1) (q' + 1) (by omega)) ?_
    change _ = ((HA.totalDiagram _).d q (q + 1)).hom x
    erw [HA.totalDiagram_d]
    rfl

theorem relBdy_d (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    (((virtualRel (closedAtlas SA hv s) R h).obj K1).d q' (q' + 1)).hom
        (relBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relBdy SA hv R hts K0 K1 hK k hk h (q + 1) (q' + 1) (by omega)
        ((((virtualRel (closedAtlas SA hv t) R h).obj K0).d q (q + 1)).hom x) := by
  change ((HA.totalDiagram _).d q' (q' + 1)).hom _ = _
  erw [HA.totalDiagram_d]
  refine (flagShift_flagD k _
    (fun I J _ m m' m1 m1' e e1 hm y => relBdyVert_d SA hv R hts K0 K1 hK k hk I J m m' m1 m1'
      e e1 hm y)
    (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) q q' (q + 1) (q' + 1) hq rfl rfl x).trans ?_
  · change transitionWeight SA.atlas.lab R h J J' •
        ((relTransfer (closedAtlas SA hv s) R I J x1 e' x2).app K1).f p'
          (relBdyVert SA hv R hts K0 K1 hK k hk I J p p' ep y) =
      relBdyVert SA hv R hts K0 K1 hK k hk I' J' p p' ep
        (transitionWeight SA.atlas.lab R h J J' •
          ((relTransfer (closedAtlas SA hv t) R I J x1 e' x2).app K0).f p y)
    rw [map_smul, relBdyVert_transfer]
  · refine congrArg (relBdy SA hv R hts K0 K1 hK k hk h (q + 1) (q' + 1) (by omega)) ?_
    change _ = ((HA.totalDiagram _).d q (q + 1)).hom x
    erw [HA.totalDiagram_d]
    rfl

/-! ### Restriction and boundary arrow -/

theorem pushBdy_res (L0 : KSet ↥(closedStratum SA.baseStrata t))
    (L1 : KSet ↥(closedStratum SA.baseStrata s))
    (hL : ∀ z ∈ L1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ L0.1)
    (h0 : L0.1 ⊆ K0.1) (h1 : L1.1 ⊆ K1.1) (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    (((virtualBd (closedAtlas SA hv s) R h).res K1 L1 h1).f q').hom
        (pushBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      pushBdy SA hv R hts L0 L1 hL k hk h q q' hq
        ((((virtualRel (closedAtlas SA hv t) R h).res K0 L0 h0).f q).hom x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0)
    (boundaryRestrict (closedAtlas SA hv s) R I J K1 L1 h1) (fun i z => ?_) _ _ _ _ _ y
  have e' : pushBdyFix SA hv R hts K0 K1 hK I J ≫
        boundaryRestrict (closedAtlas SA hv s) R I J K1 L1 h1 =
      twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0 ≫
        pushBdyFix SA hv R hts L0 L1 hL I J := by
    unfold pushBdyFix twistedRestrict boundaryRestrict
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold pushBdyRaw rawRestrict boundaryRawRestrict
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') z

theorem relBdy_res (L0 : KSet ↥(closedStratum SA.baseStrata t))
    (L1 : KSet ↥(closedStratum SA.baseStrata s))
    (hL : ∀ z ∈ L1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ L0.1)
    (h0 : L0.1 ⊆ K0.1) (h1 : L1.1 ⊆ K1.1) (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    (((virtualRel (closedAtlas SA hv s) R h).res K1 L1 h1).f q').hom
        (relBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relBdy SA hv R hts L0 L1 hL k hk h q q' hq
        ((((virtualRel (closedAtlas SA hv t) R h).res K0 L0 h0).f q).hom x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0)
    (twistedRestrict (closedAtlas SA hv s) R I J K1 L1 h1) (fun i z => ?_) _ _ _ _ _ y
  have e' : relBdyFix SA hv R hts K0 K1 hK I J ≫
        twistedRestrict (closedAtlas SA hv s) R I J K1 L1 h1 =
      twistedRestrict (closedAtlas SA hv t) R I J K0 L0 h0 ≫
        relBdyFix SA hv R hts L0 L1 hL I J := by
    unfold relBdyFix twistedRestrict
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold relBdyRaw rawRestrict
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') z

theorem pushBdyFix_incl (I J : Finset ι) :
    pushBdyFix SA hv R hts K0 K1 hK I J ≫ boundaryChainIncl (closedAtlas SA hv s) R I J K1 =
      relBdyFix SA hv R hts K0 K1 hK I J := by
  unfold pushBdyFix relBdyFix boundaryChainIncl
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold pushBdyRaw relBdyRaw rawBoundaryIncl
  erw [HA.pairMap_comp]
  rfl

theorem boundaryArrow_pushBdyVert (I J : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    (((boundaryArrow (closedAtlas SA hv s) R I J).app K1).f m').hom
        (pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e y) =
      relBdyVert SA hv R hts K0 K1 hK k hk I J m m' e y := by
  unfold pushBdyVert relBdyVert
  by_cases hm : m ≤ SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  · have hi : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        (((SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - m).toNat : ℕ) : ℤ) =
          m := by omega
    erw [regradeShift_eq _ _ _ _ _ _ _ hi, regradeShift_eq _ _ _ _ _ _ _ hi]
    unfold boundaryArrow
    change ((HomologicalComplex.extendMap (boundaryChainIncl (closedAtlas SA hv s) R I J K1)
      (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))).f m').hom _ = _
    rw [HomologicalComplex.extendMap_f (i := (SA.baseStrata.dim t +
        (GA.dimE SA.atlas.lab Finset.univ : ℤ) - m).toNat) (i' := m') (h := by
          change SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - _ = m'
          omega)]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [iso_hom_inv]
    refine congrArg _ ?_
    exact ConcreteCategory.congr_hom (congrArg
      (fun φ : twistedChains (closedAtlas SA hv t) R I J K0 ⟶
          twistedChains (closedAtlas SA hv s) R I J K1 => φ.f _)
      (pushBdyFix_incl SA hv R hts K0 K1 hK I J)) _
  · have hm' : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) < m := by omega
    unfold regradeShift
    simp only [dif_neg hm]
    exact map_zero _

theorem pushBdy_arrow (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    (((virtualBoundaryArrow (closedAtlas SA hv s) R h).app K1).f q').hom
        (pushBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      relBdy SA hv R hts K0 K1 hK k hk h q q' hq x := by
  have key : (HA.flagSumMap (bdDiagramArrow (closedAtlas SA hv s) R h K1) q').comp
      (pushBdy SA hv R hts K0 K1 hK k hk h q q' hq) =
        relBdy SA hv R hts K0 K1 hK k hk h q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply]
    unfold pushBdy relBdy
    rw [flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
    refine congrArg (fun z => HA.flagSumIn (relDiagram (closedAtlas SA hv s) R h K1) p q'
      (HA.flagIn (relDiagram (closedAtlas SA hv s) R h K1) p (q' + (p : ℤ)) σ z)) ?_
    exact boundaryArrow_pushBdyVert SA hv R hts K0 K1 hK k hk _ _ _ _ _ y
  exact LinearMap.congr_fun key x

/-! ### Composition of `relBdy` followed by `pushBdy` -/

theorem pushBdy_comp_relBdy {r : S} (hrt : r < t)
    (Kr : KSet ↥(closedStratum SA.baseStrata r))
    (hKr : ∀ z ∈ K0.1, ∀ hz : SA.baseStrata.level z.val ≤ r,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata r)) ∈ Kr.1)
    (hKrs : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ r,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata r)) ∈ Kr.1)
    (k1 k2 : ℤ) (hk1 : SA.baseStrata.dim t = SA.baseStrata.dim r + k1)
    (hk2 : SA.baseStrata.dim s = SA.baseStrata.dim r + k2)
    (hk12 : k2 = k1 + k)
    (q q' q'' : ℤ) (hq : q' = q + k1) (hq' : q'' = q' + k) (hq'' : q'' = q + k2)
    (x : ((virtualRel (closedAtlas SA hv r) R h).obj Kr).X q) :
    pushBdy SA hv R hts K0 K1 hK k hk h q' q'' hq'
        (relBdy SA hv R hrt Kr K0 hKr k1 hk1 h q q' hq x) =
      pushBdy SA hv R (hrt.trans hts) Kr K1 hKrs k2 hk2 h q q'' hq'' x := by
  unfold pushBdy relBdy
  refine flagShift_comp k1 k k2 _ _ _ hk12 (fun I J _ m m' m'' em em' em'' y => ?_)
    q q' q'' hq hq' hq'' x
  refine regradeShift_comp _ _ _ (fun i z => ?_) _ _ _ _ _ _ _ _ _ y
  have e' : relBdyFix SA hv R hrt Kr K0 hKr I J ≫ pushBdyFix SA hv R hts K0 K1 hK I J =
      pushBdyFix SA hv R (hrt.trans hts) Kr K1 hKrs I J := by
    unfold relBdyFix pushBdyFix
    erw [fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold relBdyRaw pushBdyRaw
    erw [HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') z

/-! ### Comparison with `pushOp` on `fullSupport _` -/

omit [Fintype ι] in
theorem fullSupport_compat :
    ∀ z ∈ (fullSupport ↥(closedStratum SA.baseStrata s)).1,
      ∀ hz : SA.baseStrata.level z.val ≤ t,
        (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈
          (fullSupport ↥(closedStratum SA.baseStrata t)).1 :=
  fun _ _ _ => Set.mem_univ _

theorem relBdy_fullSupport_eq_pushOp (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj (fullSupport _)).X q) :
    relBdy SA hv R hts (fullSupport _) (fullSupport _) (fullSupport_compat SA) k hk h q q' hq x =
      pushOp SA hv R h (fullSupport _) (s := t) (t := s) hts.le k hk q q' hq x := by
  rfl

/-! ### Vanishing over empty compact sets and points outside the lower stratum -/

theorem virtualRel_empty_eq_zero (q : ℤ)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj ⟨∅, isCompact_empty⟩).X q) :
    x = 0 := by
  refine flagSum_eq_zero (fun a b _ m y => ?_) q x
  refine partialRel_eq_zero_of_supp (closedAtlas SA hv t) R a b ⟨∅, isCompact_empty⟩ m
    (fun p hp => ?_) y
  obtain ⟨-, z, hz, -⟩ := hp
  exact Set.not_mem_empty z hz

theorem res_pointK_pushBdy_eq_zero (x1 : ↥(closedStratum SA.baseStrata s))
    (hnot : ¬ SA.baseStrata.level x1.val ≤ t) (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj (fullSupport _)).X q) :
    (((virtualBd (closedAtlas SA hv s) R h).res (fullSupport _) (pointK x1)
        (Set.subset_univ _)).f q').hom
        (pushBdy SA hv R hts (fullSupport _) (fullSupport _) (fullSupport_compat SA)
          k hk h q q' hq x) = 0 := by
  have hL : ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ (⟨∅, isCompact_empty⟩ : KSet _).1 := by
    intro z hz hlev
    change z = x1 at hz
    subst hz
    exact absurd hlev hnot
  rw [pushBdy_res SA hv R hts (fullSupport _) (fullSupport _) (fullSupport_compat SA)
    k hk h ⟨∅, isCompact_empty⟩ (pointK x1) hL (Set.subset_univ _) (Set.subset_univ _) q q' hq x]
  rw [virtualRel_empty_eq_zero SA hv R h q
    ((((virtualRel (closedAtlas SA hv t) R h).res (fullSupport _) ⟨∅, isCompact_empty⟩
      (Set.subset_univ _)).f q).hom x)]
  exact map_zero _

theorem res_pointK_relBdy_eq_zero (x1 : ↥(closedStratum SA.baseStrata s))
    (hnot : ¬ SA.baseStrata.level x1.val ≤ t) (q q' : ℤ) (hq : q' = q + k)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj (fullSupport _)).X q) :
    (((virtualRel (closedAtlas SA hv s) R h).res (fullSupport _) (pointK x1)
        (Set.subset_univ _)).f q').hom
        (relBdy SA hv R hts (fullSupport _) (fullSupport _) (fullSupport_compat SA)
          k hk h q q' hq x) = 0 := by
  have hL : ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ (⟨∅, isCompact_empty⟩ : KSet _).1 := by
    intro z hz hlev
    change z = x1 at hz
    subst hz
    exact absurd hlev hnot
  rw [relBdy_res SA hv R hts (fullSupport _) (fullSupport _) (fullSupport_compat SA)
    k hk h ⟨∅, isCompact_empty⟩ (pointK x1) hL (Set.subset_univ _) (Set.subset_univ _) q q' hq x]
  rw [virtualRel_empty_eq_zero SA hv R h q
    ((((virtualRel (closedAtlas SA hv t) R h).res (fullSupport _) ⟨∅, isCompact_empty⟩
      (Set.subset_univ _)).f q).hom x)]
  exact map_zero _

end Push

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
