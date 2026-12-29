import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.Slice
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic

/-!
# Helper lemmas for `StepCorner.Chain`

Injectivity, slice inclusion, acyclicity, and boundary pushforward factoring into `strataDiagram`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
open ImplicitAtlas.Impl.Full.VA.SliceQuasiIso
open scoped Classical TensorProduct DirectSum

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers

/-! ## Section 1: Injectivity, slice inclusion, and acyclicity helpers -/

section Helpers

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem boundarySliceMap_injective (A : GA.Atlas X ι d) (I : Finset ι) :
    Function.Injective (VA.boundarySliceMap A I) := by
  intro a b h
  have h1 : a.1.val.val = b.1.val.val := congrArg (fun p => p.val.val.2.2) h
  refine Prod.ext (Subtype.ext (Subtype.ext h1)) ?_
  funext k
  have hk : k.val ∉ I := (Finset.mem_sdiff.mp k.property).2
  have hv := congrArg (fun p => p.val.val.1 ⟨k.val, Finset.mem_univ _⟩) h
  change VA.sliceVec A I a.1.val a.2 ⟨k.val, Finset.mem_univ _⟩ =
    VA.sliceVec A I b.1.val b.2 ⟨k.val, Finset.mem_univ _⟩ at hv
  unfold VA.sliceVec at hv
  rwa [dif_neg hk, dif_neg hk] at hv

theorem boundarySliceRawMap_injective (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet X) (m : ℕ) :
    Function.Injective ((VA.boundarySliceRawMap A R I K).f m).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := proj_surjective R (VA.boundarySliceSupport A I K)ᶜ m x
  rw [VA.boundarySliceRawMap, pairMap_proj_apply, proj_eq_zero] at hx
  rw [proj_eq_zero]
  have hinj := boundarySliceMap_injective A I
  have hle : ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (VA.boundarySupport A I I K)ᶜ m ≤
      Finsupp.supported R R {σ : C(Pt m, ↥(VA.boundaryPart A I I)) |
        Set.range (σ : Pt m → ↥(VA.boundaryPart A I I)) ⊆ (VA.boundarySupport A I I K)ᶜ} :=
    supp_le_of_single R _ fun σ hσ => (Finsupp.mem_supported R _).mpr fun τ hτ => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hτ
      have hτ' : τ = σ := by
        by_contra hne
        exact hτ (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hτ'
      exact hσ
  have hc : ∀ σ ∈ c.support,
      Set.range (DFunLike.coe (F := C(Pt m, VA.BoundarySliceSpace A I)) σ) ⊆
        (VA.boundarySliceSupport A I K)ᶜ := by
    intro σ hσ
    let σ' : C(Pt m, VA.BoundarySliceSpace A I) := σ
    let c' : Finsupp (C(Pt m, VA.BoundarySliceSpace A I)) R := c
    have hcomp_inj : Function.Injective
        (fun τ : C(Pt m, VA.BoundarySliceSpace A I) => (VA.boundarySliceMap A I).comp τ) :=
      fun τ₁ τ₂ h => ContinuousMap.ext fun t => hinj (ContinuousMap.congr_fun h t)
    have hmem : (VA.boundarySliceMap A I).comp σ' ∈
        (SmallChains.push R m (VA.boundarySliceMap A I) c).support := by
      rw [Finsupp.mem_support_iff] at hσ ⊢
      let p : Finsupp (C(Pt m, ↥(VA.boundaryPart A I I))) R :=
        SmallChains.push R m (VA.boundarySliceMap A I) c
      have heval : p ((VA.boundarySliceMap A I).comp σ') = c' σ' := by
        change Finsupp.mapDomain _ c' _ = c' σ'
        exact Finsupp.mapDomain_apply hcomp_inj c' σ'
      change p ((VA.boundarySliceMap A I).comp σ') ≠ 0
      rwa [heval]
    have hrange := ((Finsupp.mem_supported R _).mp (hle hx)) hmem
    rintro _ ⟨t, rfl⟩
    exact hrange ⟨t, rfl⟩
  let c' : Finsupp (C(Pt m, VA.BoundarySliceSpace A I)) R := c
  change c' ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R _ m
  rw [← Finsupp.sum_single c']
  exact Submodule.sum_mem _ fun σ hσ => single_mem_supp R (hc σ hσ) (c' σ)

theorem boundarySliceChainMap_injective (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (I : Finset ι) (K : KSet X) (m : ℕ) :
    Function.Injective ((VA.boundarySliceChainMap A R I K).f m).hom := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  let inS := fixedIncl R A.lab Finset.univ _ (VA.boundarySliceChainAct A R I K) θ
  let inB := fixedIncl R A.lab Finset.univ _ (VA.boundaryChainAct A R I I K) θ
  let avS := fixedAvg R A.lab Finset.univ _ (VA.boundarySliceChainAct A R I K) θ
    (boundarySliceChainAct_mul A R I K) hu
  have hnat : VA.boundarySliceChainMap A R I K ≫ inB = inS ≫ VA.boundarySliceRawMap A R I K :=
    fixedIncl_naturality R _ _ _ _ _ _ (VA.boundarySliceRawMap A R I K) θ _
  have hia : inS ≫ avS = 𝟙 _ := fixedIncl_avg R _ _ _ _ θ _ hu
  intro x y hxy
  have h1 : ((VA.boundarySliceRawMap A R I K).f m).hom ((inS.f m).hom x) =
      ((VA.boundarySliceRawMap A R I K).f m).hom ((inS.f m).hom y) := by
    have hx := congrArg (fun φ => (φ.f m).hom x) hnat
    have hy := congrArg (fun φ => (φ.f m).hom y) hnat
    exact hx.symm.trans ((congrArg (inB.f m).hom hxy).trans hy)
  have h2 := boundarySliceRawMap_injective A R I K m h1
  have hx := congrArg (fun φ => (φ.f m).hom x) hia
  have hy := congrArg (fun φ => (φ.f m).hom y) hia
  exact hx.symm.trans ((congrArg (avS.f m).hom h2).trans hy)

def boundarySliceInclRaw (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet X) :
    HA.singularPair R (VA.boundarySliceSupport A I K)ᶜ ⟶
      HA.singularPair R (VA.sliceSupport A I K)ᶜ :=
  HA.pairMap R _ _ (VA.boundarySliceIncl A I) (fun _ h => h)

def boundarySliceInclChains (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet X) :
    VA.boundarySliceChains A R I K ⟶ VA.sliceChains A R I K :=
  VA.fixedMap R A.lab Finset.univ _ (VA.boundarySliceChainAct A R I K) _
    (VA.sliceChainAct A R I K) (boundarySliceInclRaw A R I K)
    (fun g => by
      unfold VA.boundarySliceChainAct boundarySliceInclRaw VA.sliceChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]; rfl)

theorem boundarySliceIncl_sliceChainMap (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet X) :
    boundarySliceInclChains A R I K ≫ VA.sliceChainMap A R I K =
      VA.boundarySliceChainMap A R I K ≫ VA.boundaryChainIncl A R I I K := by
  unfold boundarySliceInclChains VA.sliceChainMap VA.boundarySliceChainMap VA.boundaryChainIncl
  rw [VA.fixedMap_comp, VA.fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundarySliceInclRaw VA.sliceRawMap VA.boundarySliceRawMap VA.rawBoundaryIncl
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem sliceChainMap_quasiIso (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (I : Finset ι) (K : KSet X) :
    ∀ n : ℕ, Function.Bijective
      (HomologicalComplex.homologyMap (VA.sliceChainMap A R I K) n).hom := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  haveI : QuasiIso (VA.sliceChainMap A R I K) := by
    refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.quasiIso_fixedMap
      A.lab Finset.univ _ _ (sliceChainAct A R I K)
      (deformChainAct A R I I K) (sliceRawMap A R I K) (sliceRawMap_equivariant A R I K)
      (fun g h => by
        unfold sliceChainAct
        rw [HA.pairMap_comp]
        exact RelativePartial.pairCongr fun ⟨y, v⟩ => Prod.ext
          (Subtype.ext (A.charts.act_mul I _ _ y.val))
          (funext fun a => by
            change GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset (g * h)) v a =
              GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset g)
                (GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset h) v) a
            simp [GA.rhoI, GA.gammaRes, map_mul]))
      (fun g h => deformChainAct_mul A R I I K g h)
      (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
      (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
    exact slice_pair_isoK A R I K _ rfl _ n
  intro n
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (VA.sliceChainMap A R I K) n)).mp inferInstance

theorem boundarySliceChainMap_quasiIso (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (I : Finset ι) (K : KSet X) :
    ∀ n : ℕ, Function.Bijective
      (HomologicalComplex.homologyMap (VA.boundarySliceChainMap A R I K) n).hom := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  haveI : QuasiIso (VA.boundarySliceChainMap A R I K) := by
    refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.quasiIso_fixedMap
      A.lab Finset.univ _ _ (boundarySliceChainAct A R I K)
      (boundaryChainAct A R I I K) (boundarySliceRawMap A R I K)
      (boundarySliceRawMap_equivariant A R I K) (boundarySliceChainAct_mul A R I K)
      (fun g h => boundaryChainAct_mul A R I I K g h)
      (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
      (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
    exact boundary_pair_isoK A R I K _ rfl _ n
  intro n
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (VA.boundarySliceChainMap A R I K) n)).mp inferInstance

theorem sliceChains_pointK_acyclic (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (I : Finset ι) (x : X) (n : ℕ)
    (hq : d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) ≠ 0) :
    Subsingleton ((VA.sliceChains A R I (ptK x)).homology n) := by
  let m : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)
  have hsub_re : Subsingleton (((VA.partialRel A R I I).obj (ptK x)).homology (m - (n : ℤ))) :=
    (PartialPurity.purity A I I R hU (Finset.Subset.refl I)).1.2.1 x (m - (n : ℤ)) hq
  have hN : (chainIndex m).f n = m - (n : ℤ) := rfl
  let iso := (VA.twistedChains A R I I (ptK x)).extendHomologyIso (chainIndex m) hN
  have hsub_tw : Subsingleton ((VA.twistedChains A R I I (ptK x)).homology n) := by
    refine ⟨fun a b => ?_⟩
    have h1 : iso.inv.hom a = iso.inv.hom b := hsub_re.elim _ _
    have ha : iso.hom.hom (iso.inv.hom a) = a := congrArg (fun φ => φ.hom a) iso.inv_hom_id
    have hb : iso.hom.hom (iso.inv.hom b) = b := congrArg (fun φ => φ.hom b) iso.inv_hom_id
    rw [← ha, ← hb, h1]
  have hbij := sliceChainMap_quasiIso A R hU I (ptK x) n
  refine ⟨fun a b => hbij.1 (hsub_tw.elim _ _)⟩

theorem vertexIncl_injective {R P : Type} [CommRing R] [PartialOrder P] [Fintype P]
    (D : HA.Diagram R P) (I : P) (q : ℤ) :
    Function.Injective ((HA.vertexIncl D I).f q).hom := by
  intro a b hab
  have h1 : ((HA.flagSumIn D 0 q (HA.flagIn D 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
      (HA.castX (HA.flagValue D (HA.vertexFlag I)) (by simp) a))) 0) (HA.vertexFlag I) =
    ((HA.flagSumIn D 0 q (HA.flagIn D 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
      (HA.castX (HA.flagValue D (HA.vertexFlag I)) (by simp) b))) 0) (HA.vertexFlag I) :=
    congrArg (fun z : HA.flagSum D q => (z 0) (HA.vertexFlag I)) hab
  simp only [HA.flagSumIn, HA.flagIn, DirectSum.lof_eq_of, DirectSum.of_eq_same] at h1
  have hcast : ∀ (k : ℤ) (hk : q = k) (u v : (HA.flagValue D (HA.vertexFlag I)).X q),
      HA.castX (HA.flagValue D (HA.vertexFlag I)) hk u =
        HA.castX (HA.flagValue D (HA.vertexFlag I)) hk v → u = v := by
    intro k hk u v huv; subst hk; exact huv
  exact hcast (q + ((0 : ℕ) : ℤ)) (by simp) a b h1

theorem vertexIncl_totalMap {R P : Type} [CommRing R] [PartialOrder P] [Fintype P]
    {F G : HA.Diagram R P} (φ : HA.DiagramHom F G) (I : P) :
    HA.vertexIncl F I ≫ HA.totalMap φ = φ.app I I le_rfl ≫ HA.vertexIncl G I := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change HA.flagSumMap φ q
      (HA.flagSumIn F 0 q (HA.flagIn F 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
        (HA.castX (HA.flagValue F (HA.vertexFlag I)) (by simp) y))) =
    HA.flagSumIn G 0 q (HA.flagIn G 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
      (HA.castX (HA.flagValue G (HA.vertexFlag I)) (by simp) (((φ.app I I le_rfl).f q).hom y)))
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  congr 2
  have aux : ∀ (k : ℤ) (hk : q = k),
      ((φ.app I I le_rfl).f k).hom (HA.castX (F.obj I I le_rfl) hk y) =
      HA.castX (G.obj I I le_rfl) hk (((φ.app I I le_rfl).f q).hom y) := by
    intro k hk; subst hk; rfl
  exact aux (q + ((0 : ℕ) : ℤ)) (by simp)

theorem extendXIso_inv_d {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (m : ℤ) {n1 n0 : ℕ} {q : ℤ}
    (h1 : (chainIndex m).f n1 = q) (h0 : (chainIndex m).f n0 = q + 1)
    (x : C.X n1) :
    (((HA.regradeFunctor R m).obj C).d q (q + 1)).hom
      ((C.extendXIso (chainIndex m) h1).inv.hom x) =
    (C.extendXIso (chainIndex m) h0).inv.hom ((C.d n1 n0).hom x) := by
  have hd : (C.extendXIso (chainIndex m) h1).inv ≫
      ((HA.regradeFunctor R m).obj C).d q (q + 1) =
      C.d n1 n0 ≫ (C.extendXIso (chainIndex m) h0).inv := by
    rw [Iso.inv_comp_eq]
    exact C.extend_d_eq (chainIndex m) h1 h0
  exact congrArg (fun φ => φ.hom x) hd

theorem extendXIso_inv_map {R : Type} [CommRing R]
    {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (m : ℤ) {n : ℕ} {q : ℤ}
    (hn : (chainIndex m).f n = q) (x : C.X n) :
    (((HA.regradeFunctor R m).map f).f q).hom ((C.extendXIso (chainIndex m) hn).inv.hom x) =
    (D.extendXIso (chainIndex m) hn).inv.hom ((f.f n).hom x) := by
  have hm : (C.extendXIso (chainIndex m) hn).inv ≫ ((HA.regradeFunctor R m).map f).f q =
      f.f n ≫ (D.extendXIso (chainIndex m) hn).inv := by
    rw [Iso.inv_comp_eq]
    exact HomologicalComplex.extendMap_f f (chainIndex m) hn
  exact congrArg (fun φ => φ.hom x) hm

end Helpers

/-! ## Section 2: Factoring boundary pushforwards into `strataDiagram D_exc` -/

section StrataFactor

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]

def pushToStrataRaw {s s1 : S} (D : Set S) (hD : ∀ r : S, r ≤ s → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata s)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : s < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ s,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata s)) ∈ K0.1)
    (I J : Finset ι) :
    HA.singularPair R (VA.supp (closedAtlas SA hv s) I J K0)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D I J K1)ᶜ :=
  HA.pairMap R _ _
    ⟨fun p => ⟨inclStratum SA hv I J hs.le p, hD _ p.val.2.2.property⟩,
      (inclStratum SA hv I J hs.le).continuous.subtype_mk _⟩
    (fun p hp hq => hp (pushBdy_supp SA hv hs K0 K1 hK I J p hq))

def pushToStrataFix {s s1 : S} (D : Set S) (hD : ∀ r : S, r ≤ s → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata s)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : s < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ s,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata s)) ∈ K0.1)
    (I J : Finset ι) :
    VA.twistedChains (closedAtlas SA hv s) R I J K0 ⟶
      strataChains SA hv s1 R D I J K1 :=
  VA.fixedMap R SA.atlas.lab Finset.univ _
    (VA.deformChainAct (closedAtlas SA hv s) R I J K0) _
    (strataChainAct SA hv s1 R D I J K1)
    (pushToStrataRaw SA hv R D hD K0 K1 hs hK I J)
    (fun g => by
      unfold VA.deformChainAct pushToStrataRaw strataChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]; rfl)

def pushToStrataVert {s s1 : S} (D : Set S) (hD : ∀ r : S, r ≤ s → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata s)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : s < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ s,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata s)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim s + k)
    (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((VA.partialRel (closedAtlas SA hv s) R I J).obj K0).X m →ₗ[R]
      ((HA.regradeFunctor R (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
        (strataChains SA hv s1 R D I J K1)).X m' :=
  regradeShift (fun i => ((pushToStrataFix SA hv R D hD K0 K1 hs hK I J).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

def pushToStrata {s s1 : S} (D : Set S) (hD : ∀ r : S, r ≤ s → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata s)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : s < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ s,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata s)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim s + k)
    (hU : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k) :
    ((VA.virtualRel (closedAtlas SA hv s) R hU).obj K0).X q →ₗ[R]
      (HA.totalDiagram (strataDiagram SA hv s1 R D hU K1)).X q' :=
  flagShift _ _ k (fun I J _ m m' e => pushToStrataVert SA hv R D hD K0 K1 hs hK k hk I J m m' e)
    q q' hq

private theorem totalMap_flagShift {P : Type} [PartialOrder P] [Fintype P]
    {F G H : HA.Diagram R P} (φ : HA.DiagramHom G H) (k : ℤ)
    (f : ∀ I J (h : I ≤ J) (m m' : ℤ), m' = m + k → (F.obj I J h).X m →ₗ[R] (G.obj I J h).X m')
    (g : ∀ I J (h : I ≤ J) (m m' : ℤ), m' = m + k → (F.obj I J h).X m →ₗ[R] (H.obj I J h).X m')
    (hfg : ∀ I J (h : I ≤ J) (m m' : ℤ) (e : m' = m + k) (v : (F.obj I J h).X m),
      ((φ.app I J h).f m').hom (f I J h m m' e v) = g I J h m m' e v)
    (q q' : ℤ) (hq : q' = q + k) (x : (HA.totalDiagram F).X q) :
    ((HA.totalMap φ).f q').hom (flagShift F G k f q q' hq x) =
      flagShift F H k g q q' hq x := by
  suffices hlin : (HA.flagSumMap φ q').comp (flagShift F G k f q q' hq) =
      flagShift F H k g q q' hq from LinearMap.congr_fun hlin x
  refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
    LinearMap.ext fun v => ?_
  change HA.flagSumMap φ q' (flagShift F G k f q q' hq
      (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ v))) =
    flagShift F H k g q q' hq (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ v))
  rw [flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
  congr 2
  exact hfg (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
    (by omega) v

private theorem totalMap_flagShift_comp {P : Type} [PartialOrder P] [Fintype P]
    {F0 F1 G H : HA.Diagram R P} (ψ : HA.DiagramHom F0 F1) (φ : HA.DiagramHom G H) (k : ℤ)
    (f : ∀ I J (h : I ≤ J) (m m' : ℤ), m' = m + k → (F0.obj I J h).X m →ₗ[R] (G.obj I J h).X m')
    (g : ∀ I J (h : I ≤ J) (m m' : ℤ), m' = m + k → (F1.obj I J h).X m →ₗ[R] (H.obj I J h).X m')
    (hfg : ∀ I J (h : I ≤ J) (m m' : ℤ) (e : m' = m + k) (v : (F0.obj I J h).X m),
      ((φ.app I J h).f m').hom (f I J h m m' e v) =
        g I J h m m' e (((ψ.app I J h).f m).hom v))
    (q q' : ℤ) (hq : q' = q + k) (x : (HA.totalDiagram F0).X q) :
    ((HA.totalMap φ).f q').hom (flagShift F0 G k f q q' hq x) =
      flagShift F1 H k g q q' hq (((HA.totalMap ψ).f q).hom x) := by
  suffices hlin : (HA.flagSumMap φ q').comp (flagShift F0 G k f q q' hq) =
      (flagShift F1 H k g q q' hq).comp (HA.flagSumMap ψ q) from LinearMap.congr_fun hlin x
  refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
    LinearMap.ext fun v => ?_
  change HA.flagSumMap φ q' (flagShift F0 G k f q q' hq
      (HA.flagSumIn F0 p q (HA.flagIn F0 p (q + (p : ℤ)) σ v))) =
    flagShift F1 H k g q q' hq (HA.flagSumMap ψ q
      (HA.flagSumIn F0 p q (HA.flagIn F0 p (q + (p : ℤ)) σ v)))
  rw [flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in,
    HA.flagSumMap_in, HA.flagColumnMap_in, flagShift_in]
  congr 2
  exact hfg (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
    (by omega) v

theorem pushToStrata_incl {s s1 : S} (D : Set S) (hD : ∀ r : S, r ≤ s → r ∈ D)
    (hD_bd : D ⊆ {r : S | r < s1})
    (K0 : KSet ↥(closedStratum SA.baseStrata s)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : s < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ s,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata s)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim s + k)
    (hU : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k)
    (x : ((VA.virtualRel (closedAtlas SA hv s) R hU).obj K0).X q) :
    ((HA.totalMap (strataDiagramIncl SA hv s1 R hD_bd hU K1)).f q').hom
      (pushToStrata SA hv R D hD K0 K1 hs hK k hk hU q q' hq x) =
      pushBdy SA hv R hs K0 K1 hK k hk hU q q' hq x := by
  unfold pushToStrata pushBdy
  refine totalMap_flagShift (R := R) (F := VA.relDiagram (closedAtlas SA hv s) R hU K0)
    (strataDiagramIncl SA hv s1 R hD_bd hU K1) k
    (fun I J _ m m' e => pushToStrataVert SA hv R D hD K0 K1 hs hK k hk I J m m' e)
    (fun I J _ m m' e => pushBdyVert SA hv R hs K0 K1 hK k hk I J m m' e)
    (fun I J hIJ m m' e v => ?_) q q' hq x
  let hIncl : strataChains SA hv s1 R D I J K1 ⟶
      VA.boundaryChains (closedAtlas SA hv s1) R I J K1 :=
    VA.fixedMap R SA.atlas.lab Finset.univ _ (strataChainAct SA hv s1 R D I J K1) _
      (VA.boundaryChainAct (closedAtlas SA hv s1) R I J K1)
      (strataRawIncl SA hv s1 R hD_bd I J K1)
      (fun g => by unfold strataChainAct strataRawIncl VA.boundaryChainAct; rw [HA.pairMap_comp]; erw [HA.pairMap_comp]; rfl)
  have hnat := regradeShift_natural
    (fun i => ((pushToStrataFix SA hv R D hD K0 K1 hs hK I J).f i).hom)
    (fun i => ((pushBdyFix SA hv R hs K0 K1 hK I J).f i).hom)
    (𝟙 (VA.twistedChains (closedAtlas SA hv s) R I J K0)) hIncl
    (fun i y => by
      have heq : pushToStrataFix SA hv R D hD K0 K1 hs hK I J ≫ hIncl =
          pushBdyFix SA hv R hs K0 K1 hK I J := by
        unfold pushToStrataFix hIncl pushBdyFix
        rw [VA.fixedMap_comp]
        apply RelativePartial.fixedCongr
        unfold pushToStrataRaw strataRawIncl pushBdyRaw
        rw [HA.pairMap_comp]
        rfl
      exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.f i) heq) y)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    m m' (by omega) v
  have h1 : (((HA.regradeFunctor R (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
      (𝟙 (VA.twistedChains (closedAtlas SA hv s) R I J K0))).f m).hom v = v := by
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f]; rfl
  erw [h1] at hnat
  exact hnat

def pushBdToStrataRaw {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (I J : Finset ι) :
    HA.singularPair R (VA.boundarySupport (closedAtlas SA hv t0) I J K0)ᶜ ⟶
      HA.singularPair R (strataSupport SA hv s1 D I J K1)ᶜ :=
  HA.pairMap R _ _
    ⟨fun p => ⟨inclStratum SA hv I J hs.le p.val, hD _ p.property⟩,
      ((inclStratum SA hv I J hs.le).continuous.comp continuous_subtype_val).subtype_mk _⟩
    (fun p hp hq => hp (pushBdy_supp SA hv hs K0 K1 hK I J p.val hq))

def pushBdToStrataFix {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (I J : Finset ι) :
    VA.boundaryChains (closedAtlas SA hv t0) R I J K0 ⟶
      strataChains SA hv s1 R D I J K1 :=
  VA.fixedMap R SA.atlas.lab Finset.univ _
    (VA.boundaryChainAct (closedAtlas SA hv t0) R I J K0) _
    (strataChainAct SA hv s1 R D I J K1)
    (pushBdToStrataRaw SA hv R D hD K0 K1 hs hK I J)
    (fun g => by
      unfold VA.boundaryChainAct pushBdToStrataRaw strataChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]; rfl)

def pushBdToStrataVert {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim t0 + k)
    (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((VA.boundaryK (closedAtlas SA hv t0) R I J).obj K0).X m →ₗ[R]
      ((HA.regradeFunctor R (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
        (strataChains SA hv s1 R D I J K1)).X m' :=
  regradeShift (fun i => ((pushBdToStrataFix SA hv R D hD K0 K1 hs hK I J).f i).hom)
    (SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

def pushBdToStrata {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim t0 + k)
    (hU : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k) :
    ((VA.virtualBd (closedAtlas SA hv t0) R hU).obj K0).X q →ₗ[R]
      (HA.totalDiagram (strataDiagram SA hv s1 R D hU K1)).X q' :=
  flagShift _ _ k (fun I J _ m m' e => pushBdToStrataVert SA hv R D hD K0 K1 hs hK k hk I J m m' e)
    q q' hq

theorem pushBdToStrata_incl {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (hD_bd : D ⊆ {r : S | r < s1})
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (k : ℤ) (hk : SA.baseStrata.dim s1 = SA.baseStrata.dim t0 + k)
    (hU : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k)
    (x : ((VA.virtualBd (closedAtlas SA hv t0) R hU).obj K0).X q) :
    ((HA.totalMap (strataDiagramIncl SA hv s1 R hD_bd hU K1)).f q').hom
      (pushBdToStrata SA hv R D hD K0 K1 hs hK k hk hU q q' hq x) =
      pushBdy SA hv R hs K0 K1 hK k hk hU q q' hq
        ((((VA.virtualBoundaryArrow (closedAtlas SA hv t0) R hU).app K0).f q).hom x) := by
  refine totalMap_flagShift_comp (R := R)
    (VA.bdDiagramArrow (closedAtlas SA hv t0) R hU K0)
    (strataDiagramIncl SA hv s1 R hD_bd hU K1) k
    (fun I J _ m m' e => pushBdToStrataVert SA hv R D hD K0 K1 hs hK k hk I J m m' e)
    (fun I J _ m m' e => pushBdyVert SA hv R hs K0 K1 hK k hk I J m m' e)
    (fun I J hIJ m m' e v => ?_) q q' hq x
  let hIncl : strataChains SA hv s1 R D I J K1 ⟶
      VA.boundaryChains (closedAtlas SA hv s1) R I J K1 :=
    VA.fixedMap R SA.atlas.lab Finset.univ _ (strataChainAct SA hv s1 R D I J K1) _
      (VA.boundaryChainAct (closedAtlas SA hv s1) R I J K1)
      (strataRawIncl SA hv s1 R hD_bd I J K1)
      (fun g => by unfold strataChainAct strataRawIncl VA.boundaryChainAct; rw [HA.pairMap_comp]; erw [HA.pairMap_comp]; rfl)
  exact regradeShift_natural
    (fun i => ((pushBdToStrataFix SA hv R D hD K0 K1 hs hK I J).f i).hom)
    (fun i => ((pushBdyFix SA hv R hs K0 K1 hK I J).f i).hom)
    (VA.boundaryChainIncl (closedAtlas SA hv t0) R I J K0) hIncl
    (fun i y => by
      have heq : pushBdToStrataFix SA hv R D hD K0 K1 hs hK I J ≫ hIncl =
          VA.boundaryChainIncl (closedAtlas SA hv t0) R I J K0 ≫
            pushBdyFix SA hv R hs K0 K1 hK I J := by
        unfold pushBdToStrataFix hIncl VA.boundaryChainIncl pushBdyFix
        rw [VA.fixedMap_comp]; erw [VA.fixedMap_comp]
        apply RelativePartial.fixedCongr
        unfold pushBdToStrataRaw strataRawIncl VA.rawBoundaryIncl pushBdyRaw
        rw [HA.pairMap_comp, HA.pairMap_comp]
        rfl
      exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.f i) heq) y)
    (SA.baseStrata.dim t0 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    m m' (by omega) v

def pushBdSliceToStrataRaw {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (I : Finset ι) :
    HA.singularPair R (VA.boundarySliceSupport (closedAtlas SA hv t0) I K0)ᶜ ⟶
      HA.singularPair R (strataSliceSupport SA hv s1 D I K1)ᶜ :=
  HA.pairMap R _ _
    ⟨fun z => ⟨StepFinal.kappaSl SA hv hs I (VA.boundarySliceIncl (closedAtlas SA hv t0) I z),
        hD _ z.1.property⟩,
      (((StepFinal.kappaSl SA hv hs I).continuous.comp
        (VA.boundarySliceIncl (closedAtlas SA hv t0) I).continuous).subtype_mk _)⟩
    (fun z hz hq => hz (StepFinal.kappa_supp SA hv hs K0 K1 hK I
      (VA.boundarySliceIncl (closedAtlas SA hv t0) I z) hq))

def pushBdSliceToStrata {t0 s1 : S} (D : Set S) (hD : ∀ r : S, r < t0 → r ∈ D)
    (K0 : KSet ↥(closedStratum SA.baseStrata t0)) (K1 : KSet ↥(closedStratum SA.baseStrata s1))
    (hs : t0 < s1)
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ K0.1)
    (I : Finset ι) :
    VA.boundarySliceChains (closedAtlas SA hv t0) R I K0 ⟶
      strataSliceChains SA hv s1 R D I K1 :=
  VA.fixedMap R SA.atlas.lab Finset.univ _
    (VA.boundarySliceChainAct (closedAtlas SA hv t0) R I K0) _
    (strataSliceChainAct SA hv s1 R D I K1)
    (pushBdSliceToStrataRaw SA hv R D hD K0 K1 hs hK I)
    (fun g => by
      unfold VA.boundarySliceChainAct pushBdSliceToStrataRaw strataSliceChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]; rfl)

def strataToBdChain {s1 : S} (D : Set S) (hD_bd : D ⊆ {r : S | r < s1})
    (I : Finset ι) (K1 : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataChains SA hv s1 R D I I K1 ⟶
      VA.boundaryChains (closedAtlas SA hv s1) R I I K1 :=
  VA.fixedMap R (closedAtlas SA hv s1).lab Finset.univ _
    (strataChainAct SA hv s1 R D I I K1) _
    (VA.boundaryChainAct (closedAtlas SA hv s1) R I I K1)
    (strataRawIncl SA hv s1 R hD_bd I I K1)
    (fun g => by
      unfold strataChainAct strataRawIncl VA.boundaryChainAct
      rw [HA.pairMap_comp]; erw [HA.pairMap_comp]; rfl)

theorem strataSliceChainMap_comm_toBd {s1 : S} (D : Set S) (hD_bd : D ⊆ {r : S | r < s1})
    (I : Finset ι) (K1 : KSet ↥(closedStratum SA.baseStrata s1)) :
    strataSliceChainMap SA hv s1 R D I K1 ≫ strataToBdChain SA hv R D hD_bd I K1 =
      strataSliceIncl SA hv s1 R D I K1 ≫
        VA.boundarySliceChainMap (closedAtlas SA hv s1) R I K1 := by
  unfold strataSliceChainMap strataToBdChain strataSliceIncl VA.boundarySliceChainMap
  rw [VA.fixedMap_comp, VA.fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold strataSliceRawMap strataRawIncl strataSliceRawIncl VA.boundarySliceRawMap
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem strataToBdChain_injective {s1 : S} (D : Set S) (hD_bd : D ⊆ {r : S | r < s1})
    (hU : GA.UnitsAt SA.atlas.lab R) (I : Finset ι)
    (K1 : KSet ↥(closedStratum SA.baseStrata s1)) (k : ℕ) :
    Function.Injective (((strataToBdChain SA hv R D hD_bd I K1).f k).hom) := by
  let A1 := closedAtlas SA hv s1
  intro a b hab
  have hk_idx : (chainIndex (chainShift A1)).f k = chainShift A1 - (k : ℤ) := rfl
  let e := (strataChains SA hv s1 R D I I K1).extendXIso (chainIndex (chainShift A1)) hk_idx
  have h1 := extendXIso_inv_map (strataToBdChain SA hv R D hD_bd I K1) (chainShift A1) hk_idx a
  have h2 := extendXIso_inv_map (strataToBdChain SA hv R D hD_bd I K1) (chainShift A1) hk_idx b
  have h3 : (((strataDiagramIncl SA hv s1 R hD_bd hU K1).app I I le_rfl).f
      (chainShift A1 - (k : ℤ))).hom (e.inv.hom a) =
    (((strataDiagramIncl SA hv s1 R hD_bd hU K1).app I I le_rfl).f
      (chainShift A1 - (k : ℤ))).hom (e.inv.hom b) :=
    h1.trans ((congrArg _ hab).trans h2.symm)
  have h4 := strataDiagramIncl_injective SA hv s1 R hD_bd hU K1 I I (Finset.Subset.refl I) _ h3
  have h5 : e.hom.hom (e.inv.hom a) = e.hom.hom (e.inv.hom b) := congrArg e.hom.hom h4
  have ha : e.hom.hom (e.inv.hom a) = a := congrArg (fun ψ => ψ.hom a) e.inv_hom_id
  have hb : e.hom.hom (e.inv.hom b) = b := congrArg (fun ψ => ψ.hom b) e.inv_hom_id
  exact ha.symm.trans (h5.trans hb)

end StrataFactor

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers

end
