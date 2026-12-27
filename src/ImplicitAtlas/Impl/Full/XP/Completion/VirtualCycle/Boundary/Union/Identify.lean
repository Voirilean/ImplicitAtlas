import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Chains
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Point
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# The orientation identification of a disjoint union restricted to one piece

The identification of the union, evaluated on compacta of a piece, satisfies the local formula
of the identification of that piece, hence equals it.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open scoped TensorProduct

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Piece

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d)

/-! ## The regular loci -/

def reg (I : Finset ι) :
    C((GA.Atlas.ofPre P hP).Regular I, (GA.Atlas.ofPre S hS).Regular I) :=
  ⟨fun y => ⟨A.E.f I y.val, (A.E.reg I y.val).mpr y.property⟩,
    ((A.E.emb I).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem reg_openEmbedding (I : Finset ι) : IsOpenEmbedding (A.reg hP hS I) := by
  have h1 : IsOpenEmbedding (fun y : (GA.Atlas.ofPre P hP).Regular I =>
      (A.E.f I y.val : (GA.Atlas.ofPre S hS).charts.space I)) :=
    (show IsOpenEmbedding (A.E.f I) from ⟨A.E.emb I, A.E.opn I⟩).comp
      ((GA.Atlas.ofPre P hP).reg_open I).isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding
      (Subtype.val : (GA.Atlas.ofPre S hS).Regular I → (GA.Atlas.ofPre S hS).charts.space I) :=
    ((GA.Atlas.ofPre S hS).reg_open I).isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.of_comp_iff _ h2).mp h1

theorem reg_injective (I : Finset ι) : Function.Injective (A.reg hP hS I) :=
  (A.reg_openEmbedding hP hS I).injective

theorem reg_bd (I : Finset ι) (y : (GA.Atlas.ofPre P hP).Regular I) :
    y.val ∈ (GA.Atlas.ofPre P hP).charts.bd I ↔
      (A.reg hP hS I y).val ∈ (GA.Atlas.ofPre S hS).charts.bd I :=
  (A.bd I y.val).symm

theorem reg_foot (I : Finset ι) (x : X) (y : (GA.Atlas.ofPre P hP).Regular I)
    (p : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I y.val ((GA.Atlas.ofPre P hP).base x)) :
    GA.Foot (GA.Atlas.ofPre S hS).transitions ∅ I (A.reg hP hS I y).val
      ((GA.Atlas.ofPre S hS).base (A.j x)) :=
  (A.E.foot ∅ I y.val _).mpr ⟨P.base x, A.base x, p⟩

theorem mem_boundary (x : X) :
    x ∈ (GA.Atlas.ofPre P hP).boundary ↔ A.j x ∈ (GA.Atlas.ofPre S hS).boundary := by
  show P.base x ∈ P.charts.bd ∅ ↔ S.base (A.j x) ∈ S.charts.bd ∅
  rw [A.base]
  exact (A.bd ∅ _).symm

/-- The chart pushforward at an interior point is the point map. -/
theorem chartPush_not_bd (R : Type) [CommRing R] (I : Finset ι)
    (y : (GA.Atlas.ofPre P hP).Regular I) (hy : y.val ∉ (GA.Atlas.ofPre P hP).charts.bd I)
    (hy' : (A.reg hP hS I y).val ∉ (GA.Atlas.ofPre S hS).charts.bd I)
    (hm : Set.MapsTo (A.reg hP hS I) {y}ᶜ {A.reg hP hS I y}ᶜ)
    (α : GA.chartLine (GA.Atlas.ofPre P hP) I y R) :
    (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) hy' R)).hom
        (chartPush (GA.Atlas.ofPre P hP) (GA.Atlas.ofPre S hS) R I (A.reg hP hS I)
          (A.reg_injective hP hS I) (A.reg_bd hP hS I) rfl y α) =
      HA.pointMap R y (A.reg hP hS I y) (GA.regDim (GA.Atlas.ofPre P hP) I) (A.reg hP hS I) hm
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom α) := by
  unfold chartPush
  rw [dif_neg hy]
  have key : ∀ {M N K L : ModuleCat.{0} R} (e₁ : M = N) (f : N ⟶ K) (e₂ : K = K) (e₃ : L = K)
      (a : M), (eqToHom e₃).hom ((eqToHom e₁ ≫ f ≫ eqToHom e₂ ≫ eqToHom e₃.symm).hom a) =
        f.hom ((eqToHom e₁).hom a) := by
    intro M N K L e₁ f e₂ e₃ a
    subst e₁ e₃
    simp
  exact key _ _ _ _ α

/-! ## Compact sections of the orientation sheaves -/

variable [Fintype ι]

variable (OA : GA.OrientationSystem X R) (OC : GA.OrientationSystem Z R)
  (θ : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).Hom
    (HA.directOpen A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)))

/-- Restriction of compact sections of the union to the piece. -/
def sig0 (K : KSet Z) :
    (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).obj K ⟶
      (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).obj (A.pre K) :=
  HA.aroundStalkMap θ K.1 ≫
    aroundPreimage A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) K.1

theorem sig0_ι (K : KSet Z) (U : Opens Z) (hU : K.1 ⊆ U.1)
    (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U) :
    A.sig0 hP hS OA OC θ K (HA.aroundι _ U K hU a) =
      HA.aroundι (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) (Opens.comap A.j U)
        (A.pre K) (Set.preimage_mono hU) ((θ.app (op U)).hom a) := by
  have h1 : HA.aroundStalkMap θ K.1 (HA.aroundι _ U K hU a) =
      colimit.ι (HA.openAroundDiagram
        (HA.directOpen A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)) K.1)
        (op ⟨U, hU⟩) ((θ.app (op U)).hom a) :=
    ConcreteCategory.congr_hom (HA.aroundStalkMap_ι θ K.1 (op ⟨U, hU⟩)) a
  change aroundPreimage A.j _ K.1 (HA.aroundStalkMap θ K.1 (HA.aroundι _ U K hU a)) = _
  rw [h1]
  exact preimage_apply A.j _ K.1 U hU _

/-- Compact sections on a compactum of the piece. -/
def sig (L : KSet X) :
    (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).obj (A.img L) ⟶
      (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).obj L :=
  A.sig0 hP hS OA OC θ (A.img L) ≫
    (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).res (A.pre (A.img L)) L
      (A.sub_pre_img L)

theorem sig_ι (L : KSet X) (U : Opens Z) (hU : (A.img L).1 ⊆ U.1)
    (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U) :
    A.sig hP hS OA OC θ L (HA.aroundι _ U (A.img L) hU a) =
      HA.aroundι (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) (Opens.comap A.j U) L
        ((A.sub_pre_img L).trans (Set.preimage_mono hU)) ((θ.app (op U)).hom a) := by
  change (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).res (A.pre (A.img L)) L
      (A.sub_pre_img L) (A.sig0 hP hS OA OC θ (A.img L) (HA.aroundι _ U (A.img L) hU a)) = _
  rw [A.sig0_ι]
  exact around_res _ _ _ _ _ _ _

theorem sig_res (L L' : KSet X) (h : L'.1 ⊆ L.1) :
    A.sig hP hS OA OC θ L ≫
        (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).res L L' h =
      (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res (A.img L) (A.img L')
          (A.img_mono h) ≫ A.sig hP hS OA OC θ L' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨U, hU, a, rfl⟩ := around_surj _ (A.img L) x
  change (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).res L L' h
      (A.sig hP hS OA OC θ L (HA.aroundι _ U (A.img L) hU a)) =
    A.sig hP hS OA OC θ L' ((VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res
      (A.img L) (A.img L') (A.img_mono h) (HA.aroundι _ U (A.img L) hU a))
  have e1 : (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res (A.img L) (A.img L')
        (A.img_mono h) (HA.aroundι _ U (A.img L) hU a) =
      HA.aroundι _ U (A.img L') ((A.img_mono h).trans hU) a :=
    around_res _ _ _ _ _ _ _
  rw [e1, A.sig_ι, A.sig_ι]
  exact around_res _ _ _ _ _ _ _

theorem res_sig (K : KSet Z) :
    (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res K (A.img (A.pre K))
        (A.img_pre_sub K) ≫ A.sig hP hS OA OC θ (A.pre K) =
      A.sig0 hP hS OA OC θ K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨U, hU, a, rfl⟩ := around_surj _ K x
  change A.sig hP hS OA OC θ (A.pre K)
      ((VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res K (A.img (A.pre K))
        (A.img_pre_sub K) (HA.aroundι _ U K hU a)) =
    A.sig0 hP hS OA OC θ K (HA.aroundι _ U K hU a)
  have e1 : (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).res K (A.img (A.pre K))
        (A.img_pre_sub K) (HA.aroundι _ U K hU a) =
      HA.aroundι _ U (A.img (A.pre K)) ((A.img_pre_sub K).trans hU) a :=
    around_res _ _ _ _ _ _ _
  rw [e1, A.sig_ι, A.sig0_ι]

theorem valueAt_ι {W : Type} [TopologicalSpace W] (O : GA.OrientationSystem W R) (B : Set W)
    (K : KSet W) (x : W) (hx : x ∈ K.1) (U : Opens W) (hU : K.1 ⊆ U.1)
    (a : (VA.vanishingOpen O B).obj U) :
    (VA.valueAt O B K x hx).hom (HA.aroundι (VA.vanishingOpen O B) U K hU a) =
      HA.openGerm O.openModule U x (hU hx)
        (a : VA.vanishingSubmodule O B U).1 := by
  have e1 : (VA.orientationSections O B).res K ⟨{x}, isCompact_singleton⟩
        (Set.singleton_subset_iff.mpr hx) (HA.aroundι (VA.vanishingOpen O B) U K hU a) =
      HA.aroundι (VA.vanishingOpen O B) U ⟨{x}, isCompact_singleton⟩
        ((Set.singleton_subset_iff.mpr hx).trans hU) a :=
    around_res _ _ _ _ _ _ _
  change HA.aroundStalkMap (VA.vanishingIncl O B) {x}
      ((VA.orientationSections O B).res K ⟨{x}, isCompact_singleton⟩
        (Set.singleton_subset_iff.mpr hx) (HA.aroundι (VA.vanishingOpen O B) U K hU a)) = _
  rw [e1]
  exact ConcreteCategory.congr_hom (HA.aroundStalkMap_ι (VA.vanishingIncl O B) {x}
    (op ⟨U, (Set.singleton_subset_iff.mpr hx).trans hU⟩)) a

variable (φ : ∀ x, OC.fiber (A.j x) →ₗ[R] OA.fiber x)
  (hφ : ∀ (U : Opens Z) (x : X) (hx : A.j x ∈ U)
    (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U),
    φ x (HA.openGerm OC.openModule U (A.j x) hx
        (a : VA.vanishingSubmodule OC (GA.Atlas.ofPre S hS).boundary U).1) =
      HA.openGerm OA.openModule (Opens.comap A.j U) x hx
        ((θ.app (op U)).hom a :
          VA.vanishingSubmodule OA (GA.Atlas.ofPre P hP).boundary (Opens.comap A.j U)).1)

include hφ in
/-- Restriction of compact sections is the frame map on values. -/
theorem valueAt_sig (L : KSet X) (x : X) (hx : x ∈ L.1)
    (t : (VA.orientationSections OC (GA.Atlas.ofPre S hS).boundary).obj (A.img L)) :
    (VA.valueAt OA (GA.Atlas.ofPre P hP).boundary L x hx).hom (A.sig hP hS OA OC θ L t) =
      φ x ((VA.valueAt OC (GA.Atlas.ofPre S hS).boundary (A.img L) (A.j x)
        (Set.mem_image_of_mem A.j hx)).hom t) := by
  obtain ⟨U, hU, a, rfl⟩ := around_surj _ (A.img L) t
  rw [A.sig_ι]
  have l := valueAt_ι (R := R) OA (GA.Atlas.ofPre P hP).boundary L x hx (Opens.comap A.j U)
    ((A.sub_pre_img L).trans (Set.preimage_mono hU)) ((θ.app (op U)).hom a)
  have r := valueAt_ι (R := R) OC (GA.Atlas.ofPre S hS).boundary (A.img L) (A.j x)
    (Set.mem_image_of_mem A.j hx) U hU a
  refine l.trans ?_
  rw [r]
  exact (hφ U x (hU (Set.mem_image_of_mem A.j hx)) a).symm

/-! ## The restricted identification -/

variable (h : GA.UnitsAt lab R)
  (jC : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre S hS) R h))
    (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary))

/-- The value on a compactum of the piece. -/
def eta (L : KSet X) :
    ((VA.virtualRel (GA.Atlas.ofPre P hP) R h).obj L).homology 0 ⟶
      (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).obj L :=
  HomologicalComplex.homologyMap
      (A.inc hP hS R h (A.img L) L (fun I J p hp => A.hmImg hP hS I J L p hp)) 0 ≫
    VA.zerothMap jC (A.img L) ≫ A.sig hP hS OA OC θ L

theorem eta_res (L L' : KSet X) (hL : L'.1 ⊆ L.1) :
    HA.resH (VA.virtualRel (GA.Atlas.ofPre P hP) R h) 0 L L' hL ≫ A.eta hP hS OA OC θ h jC L' =
      A.eta hP hS OA OC θ h jC L ≫
        (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary).res L L' hL := by
  have e := A.inc_res hP hS R h (A.img L) (A.img L') L L'
    (fun I J p hp => A.hmImg hP hS I J L p hp) (fun I J p hp => A.hmImg hP hS I J L' p hp)
    (A.img_mono hL) hL
  have z := AbsoluteRelative.zerothMap_res jC (A.img L) (A.img L') (A.img_mono hL)
  have s := A.sig_res hP hS OA OC θ L L' hL
  unfold eta HA.resH
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← e,
    HomologicalComplex.homologyMap_comp, Category.assoc, reassoc_of% z]
  simp only [Category.assoc]
  rw [s]

def etaHom : (HA.homologyModuleK (VA.virtualRel (GA.Atlas.ofPre P hP) R h) 0).Hom
    (VA.orientationSections OA (GA.Atlas.ofPre P hP).boundary) where
  app K := A.eta hP hS OA OC θ h jC K.unop
  naturality K L i := A.eta_res hP hS OA OC θ h jC K.unop L.unop (leOfHom i.unop)

/-- The identification of the union restricted to the piece. -/
def jres : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre P hP) R h))
    (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) :=
  HA.CompactCech.moduleKArrow (A.etaHom hP hS OA OC θ h jC)

theorem zerothMap_jres (L : KSet X) :
    VA.zerothMap (A.jres hP hS OA OC θ h jC) L = A.eta hP hS OA OC θ h jC L := by
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
    ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (A.eta hP hS OA OC θ h jC L)).f 0 ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom = _
  rw [HomologicalComplex.single_map_f_self]
  simp

/-! ## Slices -/

theorem slice_comm (I : Finset ι) (y : (GA.Atlas.ofPre P hP).Regular I)
    (v : GA.E lab (Finset.univ \ I)) :
    VA.sliceMap (GA.Atlas.ofPre S hS) I (A.reg hP hS I y, v) =
      A.E.deform hP hS I I (VA.sliceMap (GA.Atlas.ofPre P hP) I (y, v)) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
  funext a
  show VA.sliceVec (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) v a =
    VA.sliceVec (GA.Atlas.ofPre P hP) I y v a
  unfold VA.sliceVec
  split_ifs with ha
  · exact A.E.coord I ⟨a.val, ha⟩ y.val
  · rfl

def sliceIncl (I : Finset ι) : C(VA.SliceSpace (GA.Atlas.ofPre P hP) I,
    VA.SliceSpace (GA.Atlas.ofPre S hS) I) :=
  (A.reg hP hS I).prodMap (ContinuousMap.id (GA.E lab (Finset.univ \ I)))

theorem sliceIncl_mapsTo (I : Finset ι) (L : KSet X) :
    Set.MapsTo (A.sliceIncl hP hS I)
      (VA.sliceSupport (GA.Atlas.ofPre P hP) I L)ᶜ
      (VA.sliceSupport (GA.Atlas.ofPre S hS) I (A.img L))ᶜ := by
  intro q hq hc
  refine hq (A.hmImg hP hS I I L _ ?_)
  rw [← A.slice_comm hP hS I q.1 q.2]
  exact hc

variable (R) in
/-- Slice chains of the piece in those of the union. -/
def sliceIn (I : Finset ι) (L : KSet X) :
    VA.sliceChains (GA.Atlas.ofPre P hP) R I L ⟶
      VA.sliceChains (GA.Atlas.ofPre S hS) R I (A.img L) :=
  VA.fixedMap R lab Finset.univ _ (VA.sliceChainAct (GA.Atlas.ofPre P hP) R I L) _
    (VA.sliceChainAct (GA.Atlas.ofPre S hS) R I (A.img L))
    (HA.pairMap R _ _ (A.sliceIncl hP hS I) (A.sliceIncl_mapsTo hP hS I L))
    (fun g => by
      unfold VA.sliceChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]
      refine VA.RelativePartial.pairCongr fun q => Prod.ext (Subtype.ext ?_) rfl
      exact (A.E.act I _ q.1.val).symm)

theorem slice_tw (I : Finset ι) (L : KSet X) (hm) :
    VA.sliceChainMap (GA.Atlas.ofPre P hP) R I L ≫ A.tw hP hS R I I (A.img L) L hm =
      A.sliceIn R hP hS I L ≫ VA.sliceChainMap (GA.Atlas.ofPre S hS) R I (A.img L) := by
  unfold VA.sliceChainMap tw sliceIn
  refine (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((VA.RelativePartial.fixedCongr ?_).trans (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).symm)
  unfold VA.sliceRawMap raw
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun q => (A.slice_comm hP hS I q.1 q.2).symm

theorem vertex_inc (I : Finset ι) (L : KSet X) (n : ℕ)
    (hN : (ImplicitAtlas.chainIndex (VA.chainShift (GA.Atlas.ofPre P hP))).f n = 0) (hm) :
    VA.relVertexClass (GA.Atlas.ofPre P hP) R h I L n hN ≫
        HomologicalComplex.homologyMap (A.inc hP hS R h (A.img L) L hm) 0 =
      HomologicalComplex.homologyMap (A.tw hP hS R I I (A.img L) L (hm I I)) n ≫
        VA.relVertexClass (GA.Atlas.ofPre S hS) R h I (A.img L) n hN := by
  unfold VA.relVertexClass inc
  rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, ← HA.vertexIncl_naturality,
    HomologicalComplex.homologyMap_comp, ← Category.assoc]
  refine (congrArg (· ≫ HomologicalComplex.homologyMap
    (HA.vertexIncl (VA.relDiagram (GA.Atlas.ofPre S hS) R h (A.img L)) I) 0)
    (DiagCont.ext_inv_naturality (A.tw hP hS R I I (A.img L) L (hm I I))
      (VA.chainShift (GA.Atlas.ofPre P hP)) n hN)).trans ?_
  exact Category.assoc _ _ _

/-! ## The local formula -/

theorem vertex_slice (I : Finset ι) (L : KSet X) (n : ℕ)
    (hN : (ImplicitAtlas.chainIndex (VA.chainShift (GA.Atlas.ofPre P hP))).f n = 0) :
    HomologicalComplex.homologyMap (VA.sliceChainMap (GA.Atlas.ofPre P hP) R I L) n ≫
        VA.relVertexClass (GA.Atlas.ofPre P hP) R h I L n hN ≫
        HomologicalComplex.homologyMap (A.inc hP hS R h (A.img L) L
          (fun I J p hp => A.hmImg hP hS I J L p hp)) 0 =
      HomologicalComplex.homologyMap (A.sliceIn R hP hS I L) n ≫
        HomologicalComplex.homologyMap (VA.sliceChainMap (GA.Atlas.ofPre S hS) R I (A.img L)) n ≫
        VA.relVertexClass (GA.Atlas.ofPre S hS) R h I (A.img L) n hN := by
  have e1 := A.vertex_inc hP hS h I L n hN (fun I J p hp => A.hmImg hP hS I J L p hp)
  have e2 : HomologicalComplex.homologyMap (VA.sliceChainMap (GA.Atlas.ofPre P hP) R I L) n ≫
      HomologicalComplex.homologyMap (A.tw hP hS R I I (A.img L) L
        (fun p hp => A.hmImg hP hS I I L p hp)) n =
      HomologicalComplex.homologyMap (A.sliceIn R hP hS I L) n ≫
        HomologicalComplex.homologyMap
          (VA.sliceChainMap (GA.Atlas.ofPre S hS) R I (A.img L)) n := by
    rw [← HomologicalComplex.homologyMap_comp, A.slice_tw, HomologicalComplex.homologyMap_comp]
  rw [e1, ← Category.assoc, e2, Category.assoc]

theorem eta_apply (L : KSet X)
    (z : ((VA.virtualRel (GA.Atlas.ofPre P hP) R h).obj L).homology 0) :
    (A.eta hP hS OA OC θ h jC L).hom z =
      (A.sig hP hS OA OC θ L).hom ((VA.zerothMap jC (A.img L)).hom
        ((HomologicalComplex.homologyMap (A.inc hP hS R h (A.img L) L
          (fun I J p hp => A.hmImg hP hS I J L p hp)) 0).hom z)) := rfl

include hφ in
theorem value_slice (I : Finset ι) (L : KSet X) (x : X) (hx : x ∈ L.1) (hx' : A.j x ∈ (A.img L).1)
    (n : ℕ) (hN : (ImplicitAtlas.chainIndex (VA.chainShift (GA.Atlas.ofPre P hP))).f n = 0)
    (c : (VA.sliceChains (GA.Atlas.ofPre P hP) R I L).homology n) :
    (VA.valueAt OA (GA.Atlas.ofPre P hP).boundary L x hx).hom
        ((VA.zerothMap (A.jres hP hS OA OC θ h jC) L).hom
          ((VA.relVertexClass (GA.Atlas.ofPre P hP) R h I L n hN).hom
            ((HomologicalComplex.homologyMap
              (VA.sliceChainMap (GA.Atlas.ofPre P hP) R I L) n).hom c))) =
      φ x ((VA.valueAt OC (GA.Atlas.ofPre S hS).boundary (A.img L) (A.j x) hx').hom
        ((VA.zerothMap jC (A.img L)).hom
          ((VA.relVertexClass (GA.Atlas.ofPre S hS) R h I (A.img L) n hN).hom
            ((HomologicalComplex.homologyMap
              (VA.sliceChainMap (GA.Atlas.ofPre S hS) R I (A.img L)) n).hom
              ((HomologicalComplex.homologyMap (A.sliceIn R hP hS I L) n).hom c))))) := by
  have e := ConcreteCategory.congr_hom (A.vertex_slice hP hS h I L n hN) c
  rw [A.zerothMap_jres, A.eta_apply]
  refine (A.valueAt_sig hP hS OA OC θ φ hφ L x hx _).trans ?_
  exact congrArg (fun t => φ x ((VA.valueAt OC (GA.Atlas.ofPre S hS).boundary (A.img L)
    (A.j x) hx').hom ((VA.zerothMap jC (A.img L)).hom t))) e

variable (uA : GA.NormalProductLaws (GA.Atlas.ofPre P hP) R)
  (uC : GA.NormalProductLaws (GA.Atlas.ofPre S hS) R)
  (eA : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R OA)
  (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)

/-- The frames of the union restrict to those of the piece. -/
def FramesPiece : Prop :=
  ∀ (I : Finset ι) (x : X) (y : (GA.Atlas.ofPre P hP).Regular I)
    (p : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I y.val ((GA.Atlas.ofPre P hP).base x))
    (p' : GA.Foot (GA.Atlas.ofPre S hS).transitions ∅ I (A.reg hP hS I y).val
      ((GA.Atlas.ofPre S hS).base (A.j x)))
    (s : OC.fiber (A.j x)) (w : GA.ObsLine lab I R),
    eC I (A.j x) (A.reg hP hS I y) p' s w =
      chartPush (GA.Atlas.ofPre P hP) (GA.Atlas.ofPre S hS) R I (A.reg hP hS I)
        (A.reg_injective hP hS I) (A.reg_bd hP hS I) rfl y (eA I x y p (φ x s) w)

theorem slice_eval (I : Finset ι) (L : KSet X) (x : X) (hx : x ∈ L.1) (hx' : A.j x ∈ (A.img L).1)
    (y : (GA.Atlas.ofPre P hP).Regular I)
    (p : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I y.val ((GA.Atlas.ofPre P hP).base x))
    (p' : GA.Foot (GA.Atlas.ofPre S hS).transitions ∅ I (A.reg hP hS I y).val
      ((GA.Atlas.ofPre S hS).base (A.j x)))
    (w : GA.ObsLine lab I R) (v : GA.ObsLine lab (Finset.univ \ I) R)
    (hm : Set.MapsTo (A.sliceIncl hP hS I)
      {(y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ
      {(A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ) :
    A.sliceIn R hP hS I L ≫
        (VA.evalChains lab Finset.univ _
            (VA.sliceChainAct (GA.Atlas.ofPre S hS) R I (A.img L))
            (VA.obsCross (GA.Atlas.ofPre S hS) R uC I w v) ≫
          VA.toPoint (VA.sliceSupport (GA.Atlas.ofPre S hS) I (A.img L))
            (A.reg hP hS I y, 0)
            (VA.slice_point_mem (GA.Atlas.ofPre S hS) I (A.img L) (A.j x) hx' _ p')) =
      (VA.evalChains lab Finset.univ _ (VA.sliceChainAct (GA.Atlas.ofPre P hP) R I L)
            (VA.obsCross (GA.Atlas.ofPre P hP) R uA I w v) ≫
          VA.toPoint (VA.sliceSupport (GA.Atlas.ofPre P hP) I L) (y, 0)
            (VA.slice_point_mem (GA.Atlas.ofPre P hP) I L x hx y p)) ≫
        HA.pairMap R _ _ (A.sliceIncl hP hS I) hm := by
  have key : A.sliceIn R hP hS I L ≫
      VA.evalChains lab Finset.univ _ (VA.sliceChainAct (GA.Atlas.ofPre S hS) R I (A.img L))
        (VA.obsCross (GA.Atlas.ofPre S hS) R uC I w v) =
      VA.evalChains lab Finset.univ _ (VA.sliceChainAct (GA.Atlas.ofPre P hP) R I L)
          (VA.obsCross (GA.Atlas.ofPre P hP) R uA I w v) ≫
        HA.pairMap R _ _ (A.sliceIncl hP hS I) (A.sliceIncl_mapsTo hP hS I L) :=
    DiagCont.fixedMap_evalChains _ _ _ _ _ _ _ _ _
  have pts : HA.pairMap R _ _ (A.sliceIncl hP hS I) (A.sliceIncl_mapsTo hP hS I L) ≫
      VA.toPoint (VA.sliceSupport (GA.Atlas.ofPre S hS) I (A.img L)) (A.reg hP hS I y, 0)
        (VA.slice_point_mem (GA.Atlas.ofPre S hS) I (A.img L) (A.j x) hx' _ p') =
      VA.toPoint (VA.sliceSupport (GA.Atlas.ofPre P hP) I L) (y, 0)
          (VA.slice_point_mem (GA.Atlas.ofPre P hP) I L x hx y p) ≫
        HA.pairMap R _ _ (A.sliceIncl hP hS I) hm := by
    unfold VA.toPoint
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact VA.RelativePartial.pairCongr fun _ => rfl
  rw [← Category.assoc, key, Category.assoc, pts, Category.assoc]

theorem hom_square {K L M N : ChainComplex (ModuleCat.{0} R) ℕ} (a : K ⟶ L) (b : L ⟶ N)
    (c : K ⟶ M) (e : M ⟶ N) (sq : a ≫ b = c ≫ e) (n : ℕ) (x : K.homology n) :
    (HomologicalComplex.homologyMap b n).hom ((HomologicalComplex.homologyMap a n).hom x) =
      (HomologicalComplex.homologyMap e n).hom ((HomologicalComplex.homologyMap c n).hom x) := by
  have this := congrArg (fun m : K ⟶ N => (HomologicalComplex.homologyMap m n).hom x) sq
  simp only [HomologicalComplex.homologyMap_comp] at this
  exact this

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Piece
end
