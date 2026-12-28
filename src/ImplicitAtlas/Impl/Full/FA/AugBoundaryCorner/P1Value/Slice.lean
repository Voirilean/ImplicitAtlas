import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Push
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
The diagonal slices of a lower closed stratum inside the boundary slices of a higher one, and
the comparison of local classes along this face embedding.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

/-- A map which is an open embedding near a point induces isomorphisms on point homology of the
products with a further factor. -/
theorem prod_bijective {U V Y : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace Y] [T2Space U] [T2Space V] [T2Space Y] (R : Type) [CommRing R] (κ : C(U, V))
    (W : Set U) (hW : IsOpen W) (hκ : IsOpenEmbedding (fun w : W => κ w.val)) (u : U)
    (hu : u ∈ W) (z : Y) (n : ℕ)
    (hm : Set.MapsTo (ContinuousMap.prodMap κ (ContinuousMap.id Y)) {(u, z)}ᶜ {(κ u, z)}ᶜ) :
    Function.Bijective (HA.pointMap R (u, z) (κ u, z) n
      (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hm) := by
  let j : C(W × Y, U × Y) :=
    ContinuousMap.prodMap ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id Y)
  have hj : IsOpenEmbedding j :=
    (hW.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  let jk : C(W × Y, V × Y) := (ContinuousMap.prodMap κ (ContinuousMap.id Y)).comp j
  have hjk : IsOpenEmbedding jk := hκ.prodMap IsOpenEmbedding.id
  let v0 : W := ⟨u, hu⟩
  have hjm : Set.MapsTo j {(v0, z)}ᶜ {(u, z)}ᶜ := fun w hw e =>
    hw (hj.injective (show j w = j (v0, z) from e))
  have hjkm : Set.MapsTo jk {(v0, z)}ᶜ {(κ u, z)}ᶜ := fun w hw e =>
    hw (hjk.injective (show jk w = jk (v0, z) from e))
  have b1 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective R j hj (v0, z) (u, z)
    rfl n hjm
  have b2 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective R jk hjk (v0, z) (κ u, z)
    rfl n hjkm
  have e : ∀ a, HA.pointMap R (v0, z) (κ u, z) n jk hjkm a =
      HA.pointMap R (u, z) (κ u, z) n (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hm
        (HA.pointMap R (v0, z) (u, z) n j hjm a) := by
    intro a
    exact HA.Impl.LocalCross.pointMap_comp R _ _ _ n j _ hjm hm a
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := b1.2 a
    obtain ⟨b', rfl⟩ := b1.2 b
    rw [← e, ← e] at hab
    rw [b2.1 hab]
  · intro c
    obtain ⟨a, ha⟩ := b2.2 c
    exact ⟨_, (e a).symm.trans ha⟩

section Slices

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)
  (I : Finset ι)

/-- A regular point of the lower closed stratum, as a boundary point of the higher one. -/
def kappaReg : C((closedAtlas SA hv t).Regular I,
    GA.BoundaryRegular (closedAtlas SA hv s) I) where
  toFun y := ⟨⟨⟨y.val.val, le_trans y.val.property hts.le⟩, y.property⟩, by
    change SA.chartLevel I y.val.val < s
    exact lt_of_le_of_lt y.val.property hts⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact continuous_subtype_val.comp continuous_subtype_val

theorem kappaReg_injective : Function.Injective (kappaReg SA hv hts I) := by
  intro a b hab
  have e : a.val.val = b.val.val :=
    congrArg (fun z : GA.BoundaryRegular (closedAtlas SA hv s) I => z.val.val.val) hab
  exact Subtype.ext (Subtype.ext e)

theorem kappaReg_mapsTo (y : (closedAtlas SA hv t).Regular I) :
    Set.MapsTo (kappaReg SA hv hts I) {y}ᶜ {kappaReg SA hv hts I y}ᶜ :=
  fun _ hz e => hz (kappaReg_injective SA hv hts I e)

def kappaSl : C(SliceSpace (closedAtlas SA hv t) I,
    BoundarySliceSpace (closedAtlas SA hv s) I) :=
  ContinuousMap.prodMap (kappaReg SA hv hts I) (ContinuousMap.id _)

theorem sliceMap_kappaSl (m : SliceSpace (closedAtlas SA hv t) I) :
    (boundarySliceMap (closedAtlas SA hv s) I (kappaSl SA hv hts I m)).val =
      inclStratum SA hv I I hts.le (sliceMap (closedAtlas SA hv t) I m) := by
  rfl

include hK in
theorem kappa_supp (m : SliceSpace (closedAtlas SA hv t) I)
    (hm : kappaSl SA hv hts I m ∈ boundarySliceSupport (closedAtlas SA hv s) I K1) :
    m ∈ sliceSupport (closedAtlas SA hv t) I K0 :=
  push_supp SA hv hts K0 K1 hK I I (sliceMap (closedAtlas SA hv t) I m) hm

def kappaRaw :
    HA.singularPair R (sliceSupport (closedAtlas SA hv t) I K0)ᶜ ⟶
      HA.singularPair R (boundarySliceSupport (closedAtlas SA hv s) I K1)ᶜ :=
  HA.pairMap R _ _ (kappaSl SA hv hts I)
    (fun m hm h => hm (kappa_supp SA hv hts K0 K1 hK I m h))

theorem kappaSl_act (g : GA.Gamma SA.atlas.lab Finset.univ)
    (m : SliceSpace (closedAtlas SA hv t) I) :
    kappaSl SA hv hts I (sliceAct (closedAtlas SA hv t) I g m) =
      boundarySliceAct (closedAtlas SA hv s) I g (kappaSl SA hv hts I m) := by
  refine Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext ?_))) rfl
  rfl

theorem kappaRaw_equivariant (g : GA.Gamma SA.atlas.lab Finset.univ) :
    sliceChainAct (closedAtlas SA hv t) R I K0 g ≫ kappaRaw SA hv R hts K0 K1 hK I =
      kappaRaw SA hv R hts K0 K1 hK I ≫
        boundarySliceChainAct (closedAtlas SA hv s) R I K1 g := by
  unfold sliceChainAct kappaRaw boundarySliceChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => kappaSl_act SA hv hts I g m

def kappaCh : sliceChains (closedAtlas SA hv t) R I K0 ⟶
    boundarySliceChains (closedAtlas SA hv s) R I K1 :=
  fixedMap R SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t) R I K0)
    _ (boundarySliceChainAct (closedAtlas SA hv s) R I K1)
    (kappaRaw SA hv R hts K0 K1 hK I) (kappaRaw_equivariant SA hv R hts K0 K1 hK I)

theorem sliceChainMap_push :
    sliceChainMap (closedAtlas SA hv t) R I K0 ≫ pushFix SA hv R hts K0 K1 hK I I =
      kappaCh SA hv R hts K0 K1 hK I ≫
        boundarySliceChainMap (closedAtlas SA hv s) R I K1 := by
  unfold sliceChainMap pushFix kappaCh boundarySliceChainMap
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold sliceRawMap pushRaw kappaRaw boundarySliceRawMap
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => Subtype.ext rfl

/-- Evaluation of the obstruction orientation and localization commute with the face map. -/
theorem kappaCh_eval (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (m : SliceSpace (closedAtlas SA hv t) I)
    (hm : m ∈ sliceSupport (closedAtlas SA hv t) I K0)
    (hm' : kappaSl SA hv hts I m ∈ boundarySliceSupport (closedAtlas SA hv s) I K1)
    (hfg : Set.MapsTo (kappaSl SA hv hts I) {m}ᶜ {kappaSl SA hv hts I m}ᶜ) :
    kappaCh SA hv R hts K0 K1 hK I ≫
        (evalChains SA.atlas.lab Finset.univ _
            (boundarySliceChainAct (closedAtlas SA hv s) R I K1) ω ≫
          toPoint (boundarySliceSupport (closedAtlas SA hv s) I K1) (kappaSl SA hv hts I m) hm') =
      (evalChains SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t) R I K0) ω ≫
          toPoint (sliceSupport (closedAtlas SA hv t) I K0) m hm) ≫
        HA.pairMap R _ _ (kappaSl SA hv hts I) hfg := by
  have e1 : kappaCh SA hv R hts K0 K1 hK I ≫
        evalChains SA.atlas.lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv s) R I K1) ω =
      evalChains SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t) R I K0) ω ≫
        kappaRaw SA hv R hts K0 K1 hK I :=
    fixedMap_evalChains _ _ (kappaRaw SA hv R hts K0 K1 hK I)
      (kappaRaw_equivariant SA hv R hts K0 K1 hK I) ω
  have e2 : kappaRaw SA hv R hts K0 K1 hK I ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv s) I K1) (kappaSl SA hv hts I m) hm' =
      toPoint (sliceSupport (closedAtlas SA hv t) I K0) m hm ≫
        HA.pairMap R _ _ (kappaSl SA hv hts I) hfg := by
    unfold kappaRaw toPoint
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]

/-! ### The face map is open near the interior of the face -/

theorem interior_isOpen :
    IsOpen {y : (closedAtlas SA hv t).Regular I |
      y.val ∉ (closedAtlas SA hv t).charts.bd I} :=
  (((closedAtlas SA hv t).charts.bd_closed I).preimage continuous_subtype_val).isOpen_compl

theorem kappaReg_isOpenEmbedding (hcov : ∀ u, t ≤ u → u < s → u = t) :
    IsOpenEmbedding (fun y : {y : (closedAtlas SA hv t).Regular I |
        y.val ∉ (closedAtlas SA hv t).charts.bd I} => kappaReg SA hv hts I y.val) := by
  have hbd : ∀ y : (closedAtlas SA hv t).Regular I,
      y.val ∈ (closedAtlas SA hv t).charts.bd I ↔ SA.chartLevel I y.val.val < t :=
    fun y => Iff.rfl
  have hemb : Topology.IsEmbedding (kappaReg SA hv hts I) := by
    refine Topology.IsEmbedding.of_comp (kappaReg SA hv hts I).continuous
      (g := fun z : GA.BoundaryRegular (closedAtlas SA hv s) I => z.val.val.val)
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) ?_
    exact (show Topology.IsEmbedding
      (fun y : (closedAtlas SA hv t).Regular I => y.val.val) from
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  refine ⟨hemb.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have hrange : Set.range (fun y : {y : (closedAtlas SA hv t).Regular I |
        y.val ∉ (closedAtlas SA hv t).charts.bd I} => kappaReg SA hv hts I y.val) =
      (fun z : GA.BoundaryRegular (closedAtlas SA hv s) I => z.val.val.val) ⁻¹'
        {w | t ≤ SA.chartLevel I w} := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have hle : SA.chartLevel I y.val.val.val ≤ t := y.val.val.property
      have hnl : ¬ SA.chartLevel I y.val.val.val < t := fun h => y.property ((hbd y.val).2 h)
      change t ≤ SA.chartLevel I y.val.val.val
      exact (eq_of_le_of_not_lt hle hnl).ge
    · intro hz
      have hlt : SA.chartLevel I z.val.val.val < s := z.property
      have heq : SA.chartLevel I z.val.val.val = t := hcov _ hz hlt
      refine ⟨⟨⟨⟨z.val.val.val, heq.le⟩, z.val.property⟩, fun h => ?_⟩, ?_⟩
      · have h' : SA.chartLevel I z.val.val.val < t := (hbd _).1 h
        rw [heq] at h'
        exact lt_irrefl _ h'
      · rfl
  rw [hrange]
  exact (SA.chart_lsc I t).preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))

end Slices

/-- **The comparison of local classes along a face embedding.** -/
theorem face_core {U V Y : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Y]
    [T2Space V] [T2Space Y] (R : Type) [CommRing R] (leib : HA.RelativeShuffleLeibniz R)
    (u : U) (v : V) (z : Y) (κ : C(U, V)) (hκ : Set.MapsTo κ {u}ᶜ {v}ᶜ) (N M N2 : ℕ)
    (hNM : N = M)
    (hfg : Set.MapsTo (ContinuousMap.prodMap κ (ContinuousMap.id Y)) {(u, z)}ᶜ {(v, z)}ᶜ)
    (hinj : ∀ n, Function.Injective (HA.pointMap R (u, z) (v, z) n
      (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hfg))
    (σ : R) (hσ : σ * σ = 1)
    (ζb : (HA.singularPair R ({(u, z)}ᶜ : Set (U × Y))).cycles (N + N2))
    (ζa : (HA.singularPair R ({(v, z)}ᶜ : Set (V × Y))).cycles (N + N2))
    (hab : ((HA.singularPair R ({(v, z)}ᶜ : Set (V × Y))).iCycles (N + N2)).hom ζa =
      σ • ((HA.pairMap R ({(u, z)}ᶜ : Set (U × Y)) ({(v, z)}ᶜ : Set (V × Y))
        (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hfg).f (N + N2)).hom
          (((HA.singularPair R ({(u, z)}ᶜ : Set (U × Y))).iCycles (N + N2)).hom ζb))
    (cR : HA.pointH R u N) (ρ : R) (la : HA.pointH R v M) (w : HA.pointH R z N2)
    (hla : HEq la (σ • ρ • HA.pointMap R u v N κ hκ cR))
    (hclass : HEq (((HA.singularPair R ({(v, z)}ᶜ : Set (V × Y))).homologyπ (N + N2)).hom ζa)
      (HA.pointCross R leib v z M N2 (la ⊗ₜ[R] w))) :
    ((HA.singularPair R ({(u, z)}ᶜ : Set (U × Y))).homologyπ (N + N2)).hom ζb =
      HA.pointCross R leib u z N N2 ((ρ • cR) ⊗ₜ[R] w) := by
  subst hNM
  have hla' := eq_of_heq hla
  subst hla'
  apply hinj (N + N2)
  have n1 := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R leib u z v z κ
    (ContinuousMap.id Y) hκ (fun _ h => h) hfg N N2 (ρ • cR) w
  have hid : HA.pointMap R z z N2 (ContinuousMap.id Y) (fun _ h => h) w = w := by
    change (HomologicalComplex.homologyMap (HA.pairMap R _ _ (ContinuousMap.id Y) _) N2).hom w = w
    rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
    rfl
  rw [hid, map_smul] at n1
  refine Eq.trans ?_ n1.symm
  have hmap : ((HA.singularPair R ({(v, z)}ᶜ : Set (V × Y))).homologyπ (N + N2)).hom ζa =
      σ • HA.pointMap R (u, z) (v, z) (N + N2) (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hfg
        (((HA.singularPair R ({(u, z)}ᶜ : Set (U × Y))).homologyπ (N + N2)).hom ζb) := by
    let f := HA.pairMap R ({(u, z)}ᶜ : Set (U × Y)) ({(v, z)}ᶜ : Set (V × Y))
      (ContinuousMap.prodMap κ (ContinuousMap.id Y)) hfg
    have hc : ζa = σ • (HomologicalComplex.cyclesMap f (N + N2)).hom ζb := by
      have inj : Function.Injective
          ((HA.singularPair R ({(v, z)}ᶜ : Set (V × Y))).iCycles (N + N2)).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      apply inj
      rw [map_smul, hab]
      congr 1
      exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f (N + N2)) ζb).symm
    rw [hc, map_smul]
    congr 1
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f (N + N2)) ζb).symm
  have key := hmap.symm.trans (eq_of_heq hclass)
  have key' := congrArg (fun a => σ • a) key
  simp only [smul_smul, hσ, one_smul] at key'
  rw [key', ← map_smul, TensorProduct.smul_tmul']
  simp only [smul_smul, ← mul_assoc, hσ, one_mul]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value
