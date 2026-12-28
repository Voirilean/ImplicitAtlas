/-
Slice pushforward and local face-step lemma for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_FINAL`:
for a codimension-one incidence `t < s` in a stratified atlas `SA`, if a local cone `0`-cycle
`Wx0` on `closedAtlas SA hv s` has boundary value `bdv` and satisfies
`Wx0.1 = σ • pushBdy (iCycles zl)`, then `zl` has the corresponding interior value `int` on
`closedAtlas SA hv t`.
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerStepParts
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeHomology

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.GA.UniversalIdent
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal

/-! ### Auxiliary lemmas on `pushBdy` -/
/-- Evaluation of the orientation line commutes with maps of fixed twisted chains. -/
theorem fixedMap_evalChains {ι : Type} [DecidableEq ι] {L : GA.Labels.{0,0} ι} {J : Finset ι}
    {R : Type} [CommRing R] {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (ρ : GA.Gamma L J → (C ⟶ C)) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g) (ω : GA.ObsLine L J R) :
    fixedMap R L J C ρ D σ f hf ≫ evalChains L J D σ ω = evalChains L J C ρ ω ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change TensorProduct.rid R (D.X n)
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (TensorProduct.map (f.f n).hom LinearMap.id (fixedVal R L J C ρ n z))) =
    (f.f n).hom (TensorProduct.rid R (C.X n)
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (fixedVal R L J C ρ n z)))
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

section PushBdyProps

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)
  (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)

theorem pushBdyVert_d (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
    (hm : m1 = m + 1) (x : ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m) :
    ((boundaryK (closedAtlas SA hv s) R I J).obj K1).d m' m1'
        (pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e x) =
      pushBdyVert SA hv R hts K0 K1 hK k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv t) R I J).obj K0).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((pushBdyFix SA hv R hts K0 K1 hK I J).comm i j) y) _ _ _ _ _ _ _ _ hm x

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

theorem pushBdyVert_extend (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) (n : ℕ)
    (hN : (chainIndex (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).f n = m)
    (hM : (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).f n = m')
    (y : (twistedChains (closedAtlas SA hv t) R I J K0).X n) :
    pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e
        (((twistedChains (closedAtlas SA hv t) R I J K0).extendXIso
          (chainIndex (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
            hN).inv.hom y) =
      ((boundaryChains (closedAtlas SA hv s) R I J K1).extendXIso
          (chainIndex (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
            hM).inv.hom (((pushBdyFix SA hv R hts K0 K1 hK I J).f n).hom y) := by
  unfold pushBdyVert
  have hi : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (n : ℤ) = m := hN
  erw [regradeShift_eq _ _ _ _ _ _ _ hi]
  refine congrArg _ (congrArg _ ?_)
  exact iso_hom_inv _ _

theorem castX_vert {C D : HA.ComplexOf R}
    (g : ∀ (m m' : ℤ), m' = m + k → (C.X m →ₗ[R] D.X m'))
    (m m' n n' : ℤ) (em : m' = m + k) (en : n' = n + k) (u : m = n) (u' : m' = n')
    (w : C.X m) : HA.castX D u' (g m m' em w) = g n n' en (HA.castX C u w) := by
  subst u
  subst u'
  rfl

theorem pushBdy_d (h : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (relDiagram (closedAtlas SA hv t) R h K0) q) :
    HA.flagD (bdDiagram (closedAtlas SA hv s) R h K1) q'
        (pushBdy SA hv R hts K0 K1 hK k hk h q q' hq x) =
      pushBdy SA hv R hts K0 K1 hK k hk h (q + 1) (q' + 1) (by omega)
        (HA.flagD (relDiagram (closedAtlas SA hv t) R h K0) q x) := by
  refine flagShift_flagD k _
    (fun I J _ m m' m1 m1' e e1 hm y => pushBdyVert_d SA hv R hts K0 K1 hK k hk I J m m' m1 m1'
      e e1 hm y)
    (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) q q' (q + 1) (q' + 1) hq rfl rfl x
  change transitionWeight SA.atlas.lab R h J J' •
        ((boundaryTransfer (closedAtlas SA hv s) R I J x1 e' x2).app K1).f p'
          (pushBdyVert SA hv R hts K0 K1 hK k hk I J p p' ep y) =
      pushBdyVert SA hv R hts K0 K1 hK k hk I' J' p p' ep
        (transitionWeight SA.atlas.lab R h J J' •
          ((relTransfer (closedAtlas SA hv t) R I J x1 e' x2).app K0).f p y)
  rw [map_smul, pushBdyVert_transfer]

theorem pushBdy_vertex (h : GA.UnitsAt SA.atlas.lab R) (I : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv t) R I I).obj K0).X m) :
    pushBdy SA hv R hts K0 K1 hK k hk h m m' e
        (((HA.vertexIncl (relDiagram (closedAtlas SA hv t) R h K0) I).f m).hom y) =
      ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s) R h K1) I).f m').hom
        (pushBdyVert SA hv R hts K0 K1 hK k hk I I m m' e y) := by
  change pushBdy SA hv R hts K0 K1 hK k hk h m m' e
      (HA.flagSumIn _ 0 m (HA.flagIn _ 0 (m + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
        (HA.castX (HA.flagValue (relDiagram (closedAtlas SA hv t) R h K0) (HA.vertexFlag I))
          (by simp) y))) =
    HA.flagSumIn _ 0 m' (HA.flagIn _ 0 (m' + ((0 : ℕ) : ℤ)) (HA.vertexFlag I)
        (HA.castX (HA.flagValue (bdDiagram (closedAtlas SA hv s) R h K1) (HA.vertexFlag I))
          (by simp) (pushBdyVert SA hv R hts K0 K1 hK k hk I I m m' e y)))
  unfold pushBdy
  erw [flagShift_in]
  refine congrArg (fun z => HA.flagSumIn _ 0 m' (HA.flagIn _ 0 (m' + ((0 : ℕ) : ℤ))
    (HA.vertexFlag I) z)) ?_
  exact (castX_vert R k
    (C := HA.flagValue (relDiagram (closedAtlas SA hv t) R h K0) (HA.vertexFlag I))
    (D := HA.flagValue (bdDiagram (closedAtlas SA hv s) R h K1) (HA.vertexFlag I))
    (fun a b eab => pushBdyVert SA hv R hts K0 K1 hK k hk I I a b eab)
    m m' (m + ((0 : ℕ) : ℤ)) (m' + ((0 : ℕ) : ℤ)) e (by omega) (by simp) (by simp) y).symm

end PushBdyProps

/-! ### Diagonal slices and open embedding near the interior of the face -/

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

include hK in
theorem kappa_supp (m : SliceSpace (closedAtlas SA hv t) I)
    (hm : kappaSl SA hv hts I m ∈ boundarySliceSupport (closedAtlas SA hv s) I K1) :
    m ∈ sliceSupport (closedAtlas SA hv t) I K0 :=
  pushBdy_supp SA hv hts K0 K1 hK I I (sliceMap (closedAtlas SA hv t) I m) hm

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
    sliceChainMap (closedAtlas SA hv t) R I K0 ≫ pushBdyFix SA hv R hts K0 K1 hK I I =
      kappaCh SA hv R hts K0 K1 hK I ≫
        boundarySliceChainMap (closedAtlas SA hv s) R I K1 := by
  unfold sliceChainMap pushBdyFix kappaCh boundarySliceChainMap
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold sliceRawMap pushBdyRaw kappaRaw boundarySliceRawMap
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => Subtype.ext rfl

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

theorem t2_of_metric (M : Type) [MetricSpace M] : T2Space M :=
  ⟨fun x y h => by
    have hd : 0 < dist x y := dist_pos.2 h
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
      Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith)⟩⟩

theorem t2_E {ι : Type} (L : GA.Labels.{0, 0} ι) (I : Finset ι) : T2Space (GA.E L I) := by
  have h : ∀ a : ↥I, T2Space (L.E a.val) := fun a => t2_of_metric (L.E a.val)
  exact @Pi.t2Space ↥I (fun a => L.E a.val) _ h

/-- Comparison of local classes along a face embedding. -/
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

/-- Local face-step theorem using `IsLocalConeBdValueAt` directly. -/
theorem face_step_local
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
    (hcov : ∀ u, t ≤ u → u < s → u = t)
    (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (h : GA.UnitsAt SA.atlas.lab R)
    (x0 : ↥(closedStratum SA.baseStrata t)) (x1 : ↥(closedStratum SA.baseStrata s))
    (h01 : x0.val = x1.val)
    (u0 : GA.NormalProductLaws (closedAtlas SA hv t) R)
    (u1 : GA.NormalProductLaws (closedAtlas SA hv s) R)
    (zl : ((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).cycles 0)
    (σ : R) (hσ : σ * σ = 1)
    (Wx0 : (HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1))).cycles 0)
    (hWx0 : (((HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app
        (pointK x1))).iCycles 0).hom Wx0).1 =
      σ • pushBdy SA hv R hts (pointK x0) (pointK x1) (pointK_compat SA x0 x1 h01) 1 hk h 0
        (0 + 1) (by omega)
        ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).iCycles 0).hom zl))
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular (closedAtlas SA hv s) I),
      GA.Foot (closedAtlas SA hv s).transitions ∅ I y.val.val ((closedAtlas SA hv s).base x1) →
      GA.ObsLine (closedAtlas SA hv s).lab I R →
      GA.boundaryLine (closedAtlas SA hv s) I y.val y.property R → Prop)
    (hBdVal : IsLocalConeBdValueAt (closedAtlas SA hv s) R h u1 x1 Wx0 bdv)
    (int : ∀ (I : Finset ι) (y : (closedAtlas SA hv t).Regular I),
      GA.Foot (closedAtlas SA hv t).transitions ∅ I y.val ((closedAtlas SA hv t).base x0) →
      y.val ∉ (closedAtlas SA hv t).charts.bd I →
      GA.ObsLine (closedAtlas SA hv t).lab I R →
      GA.interiorLine (closedAtlas SA hv t) I y R → Prop)
    (hP : ∀ I y p hy w cc, int I y p hy w cc →
      ∃ (hdeg : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
        (cR : HA.pointH R y (GA.regDim (closedAtlas SA hv t) I)) (ρ : R),
        cc = ρ • cR ∧ ∀ (p1 : GA.Foot (closedAtlas SA hv s).transitions ∅ I
            (kappaReg SA hv hts I y).val.val ((closedAtlas SA hv s).base x1)),
          bdv I (kappaReg SA hv hts I y) p1 w
            (castL (R := R) (kappaReg SA hv hts I y) hdeg
              (σ • ρ • HA.pointMap R y (kappaReg SA hv hts I y)
                (GA.regDim (closedAtlas SA hv t) I) (kappaReg SA hv hts I)
                (kappaReg_mapsTo SA hv hts I y) cR))) :
    IsRelValueAt (closedAtlas SA hv t) R h u0 x0 zl int := by
  intro I y p hy hN b zx hzx hom w l hl v ζ hζ
  obtain ⟨hdeg, cR, ρ, hcc, HB⟩ := hP I y p hy w l hl
  obtain ⟨c', hc'⟩ := (ImplicitAtlas.Full.HA.CompactCech.NormConeSeq.homologyπ_eq_iff_boundary
    ((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)) 0 zx zl).1 hom.symm
  have hK := pointK_compat SA x0 x1 h01
  let C1 := HA.cone ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1))
  let P := fun (q q' : ℤ) (hq : q' = q + 1) =>
    pushBdy SA hv R hts (pointK x0) (pointK x1) hK 1 hk h q q' hq
  let ξ : C1.X (0 - 1) :=
    (((-(σ • P (0 - 1) 0 (by norm_num) c')) :
        ((virtualBd (closedAtlas SA hv s) R h).obj (pointK x1)).X (0 - 1 + 1)),
      (0 : ((virtualRel (closedAtlas SA hv s) R h).obj (pointK x1)).X (0 - 1)))
  let Wx : C1.cycles 0 := Wx0 + (C1.toCycles (0 - 1) 0).hom ξ
  have hWxπ : (C1.homologyπ 0).hom Wx = (C1.homologyπ 0).hom Wx0 := by
    have z0 : (C1.homologyπ 0).hom ((C1.toCycles (0 - 1) 0).hom ξ) = 0 :=
      ConcreteCategory.congr_hom (C1.toCycles_comp_homologyπ (0 - 1) 0) ξ
    change (C1.homologyπ 0).hom (Wx0 + (C1.toCycles (0 - 1) 0).hom ξ) = _
    rw [map_add, z0, add_zero]
  have hξ : ((C1.d (0 - 1) 0).hom ξ).1 = σ • P 0 1 (by norm_num)
      ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).d (0 - 1) 0).hom c') := by
    have h1 : ((C1.d (0 - 1) 0).hom ξ).1 =
        -(((virtualBd (closedAtlas SA hv s) R h).obj (pointK x1)).d 0 1).hom
          (-(σ • P (0 - 1) 0 (by norm_num) c')) := by
      have := HA.cone_d ((virtualBoundaryArrow (closedAtlas SA hv s) R h).app (pointK x1)) (0 - 1)
      change ((C1.d (0 - 1) (0 - 1 + 1)).hom ξ).1 = _
      rw [this]
      refine (congrArg Prod.fst (HA.coneD_apply _ (0 - 1) _ _)).trans ?_
      rw [HA.shiftSign_one, neg_one_smul]
      rfl
    rw [h1, map_neg, map_smul, neg_neg]
    refine congrArg (σ • ·) ?_
    have h2 := pushBdy_d SA hv R hts (pointK x0) (pointK x1) hK 1 hk h (0 - 1) 0 (by norm_num) c'
    refine Eq.trans ?_ (h2.trans ?_)
    · change (((HA.totalDiagram _).d 0 (0 + 1)).hom _) = _
      erw [HA.totalDiagram_d]
      rfl
    · change P 0 1 (by norm_num) _ = P 0 1 (by norm_num) _
      refine congrArg _ ?_
      change _ = (((HA.totalDiagram _).d (0 - 1) (0 - 1 + 1)).hom c')
      erw [HA.totalDiagram_d]
      rfl
  have hiW : ((C1.iCycles 0).hom Wx).1 = σ • P 0 1 (by norm_num)
      ((((virtualRel (closedAtlas SA hv t) R h).obj (pointK x0)).iCycles 0).hom zx) := by
    have h1 : (C1.iCycles 0).hom Wx = (C1.iCycles 0).hom Wx0 + (C1.d (0 - 1) 0).hom ξ := by
      change (C1.iCycles 0).hom (Wx0 + (C1.toCycles (0 - 1) 0).hom ξ) = _
      rw [map_add]
      congr 1
      exact ConcreteCategory.congr_hom (C1.toCycles_i (0 - 1) 0) ξ
    rw [h1, Prod.fst_add, hWx0, hξ, ← smul_add]
    refine congrArg (σ • ·) ?_
    refine (map_add (P 0 1 (by norm_num)) _ _).symm.trans (congrArg _ ?_)
    rw [hc']
    abel
  have hN' : (chainIndex (chainShift (closedAtlas SA hv s))).f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)) = 1 := by
    have e0 : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        ((GA.regDim (closedAtlas SA hv t) I +
          GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) : ℕ) : ℤ) = 0 := hN
    change SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) -
        ((GA.regDim (closedAtlas SA hv t) I +
          GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) : ℕ) : ℤ) = 1
    omega
  let a := σ • ((kappaCh SA hv R hts (pointK x0) (pointK x1) hK I).f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom b
  have hWx : ((C1.iCycles 0).hom Wx).1 =
      ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s) R h (pointK x1)) I).f (0 + 1)).hom
        (((boundaryChains (closedAtlas SA hv s) R I I (pointK x1)).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s))) hN').inv.hom
          (((boundarySliceChainMap (closedAtlas SA hv s) R I (pointK x1)).f _).hom a)) := by
    rw [hiW, hzx]
    have v1 := pushBdy_vertex SA hv R hts (pointK x0) (pointK x1) hK 1 hk h I 0 1 (by norm_num)
    refine (congrArg (σ • ·) (v1 _)).trans ?_
    have v2 := pushBdyVert_extend SA hv R hts (pointK x0) (pointK x1) hK 1 hk I I 0 1
      (by norm_num) _ hN hN'
    refine (congrArg (fun z => σ • (((HA.vertexIncl (bdDiagram
      (closedAtlas SA hv s) R h (pointK x1)) I).f 1).hom z)) (v2 _)).trans ?_
    have v3 := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)))
      (sliceChainMap_push SA hv R hts (pointK x0) (pointK x1) hK I)) b
    refine (congrArg (fun z => σ • (((HA.vertexIncl (bdDiagram
      (closedAtlas SA hv s) R h (pointK x1)) I).f 1).hom
        (((boundaryChains (closedAtlas SA hv s) R I I (pointK x1)).extendXIso
          (chainIndex (chainShift (closedAtlas SA hv s))) hN').inv.hom z))) v3).trans ?_
    unfold a
    erw [map_smul, map_smul, map_smul]
    rfl
  have hyb : y ∈ {y : (closedAtlas SA hv t).Regular I |
      y.val ∉ (closedAtlas SA hv t).charts.bd I} := hy
  haveI : T2Space ((closedAtlas SA hv t).charts.space I) :=
    (closedAtlas SA hv t).charts.hausdorff I
  haveI : T2Space ((closedAtlas SA hv s).charts.space I) :=
    (closedAtlas SA hv s).charts.hausdorff I
  have hfg : Set.MapsTo (kappaSl SA hv hts I)
      {(y, (0 : GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))}ᶜ
      {(kappaReg SA hv hts I y,
        (0 : GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))}ᶜ := by
    intro m hm e
    apply hm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext (kappaReg_injective SA hv hts I e1) e2
  let ζa := σ • (HomologicalComplex.cyclesMap (HA.pairMap R _ _ (kappaSl SA hv hts I) hfg)
    (GA.regDim (closedAtlas SA hv t) I +
      GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζ
  have hab : ((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζa =
      σ • ((HA.pairMap R _ _ (kappaSl SA hv hts I) hfg).f
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom
        (((slicePair (closedAtlas SA hv t) R I y).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζ) := by
    unfold ζa
    erw [map_smul]
    refine congrArg (σ • ·) ?_
    exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (HA.pairMap R _ _ (kappaSl SA hv hts I) hfg)
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))) ζ
  have p1 : GA.Foot (closedAtlas SA hv s).transitions ∅ I
      (kappaReg SA hv hts I y).val.val ((closedAtlas SA hv s).base x1) := by
    have p0 := (foot_closed SA hv t ∅ I y.val ((closedAtlas SA hv t).base x0)).1 p
    refine (foot_closed SA hv s ∅ I _ _).2 ?_
    change GA.Foot SA.atlas.transitions ∅ I y.val.val (SA.atlas.base x1.val)
    rw [← h01]
    exact p0
  have hζa : ((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).iCycles
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζa =
      ((evalChains (closedAtlas SA hv s).lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv s) R I (pointK x1))
          (obsCross (closedAtlas SA hv s) R u1 I w v) ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv s) I (pointK x1))
          (kappaReg SA hv hts I y, 0)
          (boundarySlice_point_mem _ I (pointK x1) x1 (Set.mem_singleton x1)
            (kappaReg SA hv hts I y) p1)).f
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom a := by
    rw [hab, hζ]
    have k1 := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f
      (GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)))
      (kappaCh_eval SA hv R hts (pointK x0) (pointK x1) hK I
        (obsCross (closedAtlas SA hv t) R u0 I w v) (y, 0)
        (slice_point_mem _ I (pointK x0) x0 (Set.mem_singleton x0) y p)
        (boundarySlice_point_mem (closedAtlas SA hv s) I (pointK x1) x1
          (Set.mem_singleton x1) (kappaReg SA hv hts I y) p1) hfg)) b
    unfold a
    erw [map_smul]
    exact congrArg (σ • ·) k1.symm
  -- Apply `hBdVal` across the degree equality `hdeg`
  have hkey :
      HEq (((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).homologyπ
          (GA.regDim (closedAtlas SA hv t) I +
            GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I))).hom ζa)
        (HA.pointCross R u1.leibniz (kappaReg SA hv hts I y)
          (0 : GA.E (closedAtlas SA hv s).lab (Finset.univ \ I))
          (GA.regDim (closedAtlas SA hv s) I - 1)
          (GA.dimE (closedAtlas SA hv s).lab (Finset.univ \ I))
          ((castL (R := R) (kappaReg SA hv hts I y) hdeg
            (σ • ρ • HA.pointMap R y (kappaReg SA hv hts I y)
              (GA.regDim (closedAtlas SA hv t) I) (kappaReg SA hv hts I)
              (kappaReg_mapsTo SA hv hts I y) cR)) ⊗ₜ[R] v)) := by
    have hdeg_sum : GA.regDim (closedAtlas SA hv t) I +
        GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I) =
        GA.regDim (closedAtlas SA hv s) I - 1 +
          GA.dimE (closedAtlas SA hv s).lab (Finset.univ \ I) := by
      rw [hdeg]; rfl
    have aux : ∀ (n : ℕ) (hn : n = GA.regDim (closedAtlas SA hv s) I - 1 +
          GA.dimE (closedAtlas SA hv s).lab (Finset.univ \ I))
        (hM : (chainIndex (chainShift (closedAtlas SA hv s))).f n = 1)
        (a' : (boundarySliceChains (closedAtlas SA hv s) R I (pointK x1)).X n)
        (hWx' : ((C1.iCycles 0).hom Wx).1 =
          ((HA.vertexIncl (bdDiagram (closedAtlas SA hv s) R h (pointK x1)) I).f (0 + 1)).hom
            (((boundaryChains (closedAtlas SA hv s) R I I (pointK x1)).extendXIso
              (chainIndex (chainShift (closedAtlas SA hv s))) hM).inv.hom
              (((boundarySliceChainMap (closedAtlas SA hv s) R I (pointK x1)).f _).hom a')))
        (ζa' : (boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).cycles n)
        (hζa' : ((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).iCycles n).hom ζa' =
          ((evalChains (closedAtlas SA hv s).lab Finset.univ _
              (boundarySliceChainAct (closedAtlas SA hv s) R I (pointK x1))
              (obsCross (closedAtlas SA hv s) R u1 I w v) ≫
            toPoint (boundarySliceSupport (closedAtlas SA hv s) I (pointK x1))
              (kappaReg SA hv hts I y, 0)
              (boundarySlice_point_mem _ I (pointK x1) x1 (Set.mem_singleton x1)
                (kappaReg SA hv hts I y) p1)).f n).hom a'),
        HEq (((boundarySlicePair (closedAtlas SA hv s) R I (kappaReg SA hv hts I y)).homologyπ n).hom ζa')
          (HA.pointCross R u1.leibniz (kappaReg SA hv hts I y)
            (0 : GA.E (closedAtlas SA hv s).lab (Finset.univ \ I))
            (GA.regDim (closedAtlas SA hv s) I - 1)
            (GA.dimE (closedAtlas SA hv s).lab (Finset.univ \ I))
            ((castL (R := R) (kappaReg SA hv hts I y) hdeg
              (σ • ρ • HA.pointMap R y (kappaReg SA hv hts I y)
                (GA.regDim (closedAtlas SA hv t) I) (kappaReg SA hv hts I)
                (kappaReg_mapsTo SA hv hts I y) cR)) ⊗ₜ[R] v)) := by
      intro n hn hM a' hWx' ζa' hζa'
      subst hn
      exact heq_of_eq (hBdVal I (kappaReg SA hv hts I y) p1 hM a' Wx hWx' hWxπ.symm w _ (HB p1) v ζa' hζa')
    exact aux _ hdeg_sum hN' a hWx ζa hζa
  have hW : IsOpen {y : (closedAtlas SA hv t).Regular I |
      y.val ∉ (closedAtlas SA hv t).charts.bd I} :=
    interior_isOpen SA hv I
  have hemb := kappaReg_isOpenEmbedding SA hv hts I hcov
  have hT : T2Space (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)) :=
    t2_E (closedAtlas SA hv t).lab (Finset.univ \ I)
  have hfg' : Set.MapsTo (ContinuousMap.prodMap (kappaReg SA hv hts I)
      (ContinuousMap.id (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I))))
      {(y, 0)}ᶜ {(kappaReg SA hv hts I y, 0)}ᶜ := hfg
  have hinj : ∀ n, Function.Injective (HA.pointMap R (y, 0)
      (kappaReg SA hv hts I y, 0) n
      (ContinuousMap.prodMap (kappaReg SA hv hts I)
        (ContinuousMap.id (GA.E (closedAtlas SA hv t).lab (Finset.univ \ I)))) hfg') :=
    fun n => (prod_bijective R (kappaReg SA hv hts I) _ hW hemb y hyb 0 n hfg').1
  rw [hcc]
  exact face_core R u1.leibniz y (kappaReg SA hv hts I y) 0
    (kappaReg SA hv hts I) (kappaReg_mapsTo SA hv hts I y)
    (GA.regDim (closedAtlas SA hv t) I) (GA.regDim (closedAtlas SA hv s) I - 1)
    (GA.dimE (closedAtlas SA hv t).lab (Finset.univ \ I)) hdeg hfg' hinj σ hσ ζ ζa hab cR ρ
    _ v (castL_heq _ hdeg _) hkey

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
