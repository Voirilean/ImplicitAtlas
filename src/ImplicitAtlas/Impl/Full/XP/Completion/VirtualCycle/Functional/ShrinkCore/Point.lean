import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp

/-!
# The local formula of the orientation identification after shrinking

The morphism of virtual cochains induced by shrinking turns an orientation identification of the
original atlas into one of the shrunken atlas. The local formula follows from the naturality of the
diagonal slices and of the exterior product of local homology classes; the bijectivity clause
follows from the uniqueness of maps satisfying the local formula.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shc

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Uniqueness of maps satisfying the local formula -/

section Unique

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)

/-- The local description of the identification, without the bijectivity clause. -/
def PointFormula
    (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary)) : Prop :=
  ∀ (I : Finset ι) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (hN : (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
    (c : (sliceChains A R I K).homology (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
    (HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct A R I K) (obsCross A R u I w v) ≫
          toPoint (sliceSupport A I K) (y, 0) (slice_point_mem A I K x hx y p))
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
      HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
          (e I x y p ((valueAt O A.boundary K x hx).hom
            ((zerothMap j K).hom ((relVertexClass A R h I K _ hN).hom
              ((HomologicalComplex.homologyMap (sliceChainMap A R I K) _).hom c)))) w) ⊗ₜ[R] v)

theorem slice_degree (I : Finset ι) (y : A.Regular I) :
    (chainIndex (chainShift A)).f (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, n = GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) := ⟨_, rfl⟩
  rw [← hn]
  have h1 := (A.regular_dimension I y.val y.property).1
  have h2 := GA.NormalProduct.sum_dim A.lab (Finset.subset_univ I)
  have h3 : (GA.regDim A I : ℤ) = d + (GA.dimE A.lab I : ℤ) := Int.toNat_of_nonneg h1
  show d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0
  omega

theorem valueAt_point (y : X)
    (s : (orientationSections O A.boundary).obj ⟨{y}, isCompact_singleton⟩) :
    (valueAt O A.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom s =
      (HA.aroundStalkMap (vanishingIncl O A.boundary) {y}).hom s := by
  have r1 : (orientationSections O A.boundary).res ⟨{y}, isCompact_singleton⟩
      ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _) = 𝟙 _ :=
    (orientationSections O A.boundary).res_id _
  show (HA.aroundStalkMap (vanishingIncl O A.boundary) {y}).hom
      (((orientationSections O A.boundary).res ⟨{y}, isCompact_singleton⟩
        ⟨{y}, isCompact_singleton⟩ (Set.Subset.refl _)).hom s) = _
  rw [r1]
  rfl

theorem value_injective (y : X) :
    Function.Injective (valueAt O A.boundary ⟨{y}, isCompact_singleton⟩ y rfl).hom := by
  intro a b hab
  rw [valueAt_point, valueAt_point] at hab
  exact DiagCont.around_vanishing_injective O A.boundary y hab

theorem tmul_cancel {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : R ≃ₗ[R] N) {a b : M} (hab : a ⊗ₜ[R] φ 1 = b ⊗ₜ[R] φ 1) : a = b := by
  have := congrArg (fun z => TensorProduct.rid R M
    (TensorProduct.map LinearMap.id φ.symm.toLinearMap z)) hab
  simpa using this

/-- A fiber element satisfying the local formula is the value of any map satisfying it. -/
theorem value_of_formula
    (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (hj : PointFormula A R h O u e j) (I : Finset ι) (x : X) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (t : O.fiber x)
    (c : (sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (ht : ∀ (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
      (HomologicalComplex.homologyMap
          (evalChains A.lab Finset.univ _ (sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
              (slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
        HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (e I x y p t w) ⊗ₜ[R] v)) :
    (valueAt O A.boundary ⟨{x}, isCompact_singleton⟩ x rfl).hom
        ((zerothMap j ⟨{x}, isCompact_singleton⟩).hom
          ((relVertexClass A R h I ⟨{x}, isCompact_singleton⟩ _ (slice_degree A I y)).hom
            ((HomologicalComplex.homologyMap
              (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) _).hom c))) = t := by
  apply (e I x y p).injective
  apply LinearMap.ext
  intro w
  obtain ⟨φ⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank (R := R) A.lab (Finset.univ \ I)
  have h1 := hj I ⟨{x}, isCompact_singleton⟩ x rfl y p hy (slice_degree A I y) c w (φ 1)
  have h2 := ht w (φ 1)
  have h3 := (Coh.pointCross_reg_bijective (R := R) u.leibniz A I (Finset.univ \ I) y hy).1
    (h1.symm.trans h2)
  have h4 := tmul_cancel R φ h3
  have hinj : Function.Injective (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact hinj h4

/-- A map satisfying the local formula equals any such map which is bijective on sections. -/
theorem formula_unique (hlo : GA.LocallyOrientable A)
    (he : GA.CompatibleIdentification A R O e)
    (j j₀ : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (hj : PointFormula A R h O u e j) (hj₀ : PointFormula A R h O u e j₀)
    (hiso : ZerothIso j₀) : j = j₀ := by
  classical
  obtain ⟨θd, hdesc, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.stalk_data A R h O hlo u e he
  have hpoint : ∀ (x : X)
      (z : ((virtualRel A R h).obj ⟨{x}, isCompact_singleton⟩).homology 0),
      (zerothMap j ⟨{x}, isCompact_singleton⟩).hom z =
        (zerothMap j₀ ⟨{x}, isCompact_singleton⟩).hom z := by
    intro x z
    by_cases hxb : x ∈ A.boundary
    · have := DiagVanish.stalk_subsingleton O A.boundary x hxb
      exact Subsingleton.elim (α := HA.openStalk (vanishingOpen O A.boundary) x) _ _
    obtain ⟨I, y0, hy0, p⟩ := A.cover x
    let y : A.Regular I := ⟨y0, hy0⟩
    have hy : y.val ∉ A.charts.bd I := fun h' =>
      hxb ((A.compatible.2.2.2.2.2.2 ∅ I _ _ p).1 h')
    have hsub : A.boundary ⊆ outsideFoot A I I ∪ A.boundary := Set.subset_union_right
    have hcl : IsClosed (outsideFoot A I I ∪ A.boundary) :=
      (((A.regularImage_open I).inter (A.regularImage_open I)).isClosed_compl).union
        A.boundary_closed
    have hxS : x ∉ outsideFoot A I I ∪ A.boundary := by
      rintro (h' | h')
      · exact h' ⟨⟨y0, hy0, p⟩, ⟨y0, hy0, p⟩⟩
      · exact hxb h'
    obtain ⟨t, ht⟩ := (around_coeffInclusion_bijective O hsub hcl x hxS).2
      (show HA.openStalk (vanishingOpen O A.boundary) x from
        (zerothMap j₀ ⟨{x}, isCompact_singleton⟩).hom z)
    obtain ⟨b, hb⟩ := (θd I x).surjective t
    have hqi := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.proved X ι d A R h
      hlo I x
    obtain ⟨c, hc⟩ := Coh.homology_surj R
      (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) hqi
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
      (((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (chainShift A)) (slice_degree A I y)).hom.hom b)
    have hb' : ((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
        (chainIndex (chainShift A)) (slice_degree A I y)).inv.hom
          ((HomologicalComplex.homologyMap
            (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) _).hom c) = b := by
      rw [hc]
      exact ConcreteCategory.congr_hom
        ((twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
          (chainIndex (chainShift A)) (slice_degree A I y)).hom_inv_id b
    have v0 := value_of_formula A R h O u e j₀ hj₀ I x y p hy _ c
      (fun w v => hdesc I x y p hy (slice_degree A I y) c w v)
    have v1 := value_of_formula A R h O u e j hj I x y p hy _ c
      (fun w v => hdesc I x y p hy (slice_degree A I y) c w v)
    have hz : (relVertexClass A R h I ⟨{x}, isCompact_singleton⟩ _ (slice_degree A I y)).hom
        ((HomologicalComplex.homologyMap
          (sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) _).hom c) = z := by
      apply (hiso ⟨{x}, isCompact_singleton⟩).1
      apply value_injective A R O x
      refine v0.trans ?_
      rw [hb', hb, valueAt_point]
      refine (around_incl_coeffInclusion O hsub x t).symm.trans ?_
      exact congrArg _ ht
    rw [← hz]
    apply value_injective A R O x
    exact v1.trans v0.symm
  have hzero : ∀ K, zerothMap j K = zerothMap j₀ K := by
    intro K
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rw [← sub_eq_zero]
    apply ImplicitAtlas.Impl.Full.HA.PureStalkGluing.eq_zero_of_points
      (orientationSections O A.boundary)
      (ImplicitAtlas.Full.XP.SheafImages.sheaf_equivalence.1 _
        (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.vanishingOpen_sheaf O
          A.boundary)) K
    intro x hx
    have hxK : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
    have r : ∀ j'' : HA.KArrow (HA.degreeZero (virtualRel A R h))
          (orientationComplex O A.boundary),
        ((orientationSections O A.boundary).res K ⟨{x}, isCompact_singleton⟩ hxK).hom
            ((zerothMap j'' K).hom s) =
          (zerothMap j'' ⟨{x}, isCompact_singleton⟩).hom
            ((HomologicalComplex.homologyMap
              ((virtualRel A R h).res K ⟨{x}, isCompact_singleton⟩ hxK) 0).hom s) :=
      fun j'' => (ConcreteCategory.congr_hom
        (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res j'' K
          ⟨{x}, isCompact_singleton⟩ hxK) s).symm
    rw [map_sub, sub_eq_zero]
    exact (r j).trans ((hpoint x _).trans (r j₀).symm)
  apply HA.KArrow.ext
  intro K
  have e0 : ∀ j'' : HA.KArrow (HA.degreeZero (virtualRel A R h))
        (orientationComplex O A.boundary),
      (j''.app K).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (((virtualRel A R h).obj K).homology 0)).hom ≫
          zerothMap j'' K ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((orientationSections O A.boundary).obj K)).inv := by
    intro j''
    unfold zerothMap
    simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  have : (j.app K).f 0 = (j₀.app K).f 0 := by
    rw [e0 j, e0 j₀, hzero]
  exact HomologicalComplex.from_single_hom_ext this

end Unique

/-! ## Transport along the shrinking -/

section Transport

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} {B : GA.Atlas X ι d} (Sh : GA.Shrinking B) (hv : GA.ShrinkValid Sh)

/-- The inclusion of the diagonal slices. -/
def sliceIncl (I : Finset ι) : C(SliceSpace (B.shrink Sh hv) I, SliceSpace B I) :=
  ContinuousMap.prodMap (Functional.Shr.g (Sh := Sh) (hv := hv) I)
    (ContinuousMap.id (GA.E B.lab (Finset.univ \ I)))

theorem sliceMap_incl (I : Finset ι) (m : SliceSpace (B.shrink Sh hv) I) :
    sliceMap B I (sliceIncl Sh hv I m) = incl Sh hv I I (sliceMap (B.shrink Sh hv) I m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
  funext a
  rfl

theorem sliceIncl_mapsTo (I : Finset ι) (K : KSet X) :
    Set.MapsTo (sliceIncl Sh hv I) (sliceSupport (B.shrink Sh hv) I K)ᶜ
      (sliceSupport B I K)ᶜ := by
  intro m hm hc
  refine hm (incl_supp Sh hv I I K (sliceMap (B.shrink Sh hv) I m) ?_)
  rw [← sliceMap_incl]
  exact hc

variable (R : Type) [CommRing R]

def sliceG (I : Finset ι) (K : KSet X) :
    HA.singularPair R (sliceSupport (B.shrink Sh hv) I K)ᶜ ⟶
      HA.singularPair R (sliceSupport B I K)ᶜ :=
  HA.pairMap R _ _ (sliceIncl Sh hv I) (sliceIncl_mapsTo Sh hv I K)

theorem sliceG_equivariant (I : Finset ι) (K : KSet X) (γ : GA.Gamma B.lab Finset.univ) :
    sliceChainAct (B.shrink Sh hv) R I K γ ≫ sliceG Sh hv R I K =
      sliceG Sh hv R I K ≫ sliceChainAct B R I K γ := by
  unfold sliceG sliceChainAct
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun _ => rfl

/-- The induced map of invariant slice chains. -/
def sliceTw (I : Finset ι) (K : KSet X) :
    sliceChains (B.shrink Sh hv) R I K ⟶ sliceChains B R I K :=
  fixedMap R B.lab Finset.univ _ (sliceChainAct (B.shrink Sh hv) R I K) _
    (sliceChainAct B R I K) (sliceG Sh hv R I K) (sliceG_equivariant Sh hv R I K)

theorem slice_natural (I : Finset ι) (K : KSet X) :
    sliceChainMap (B.shrink Sh hv) R I K ≫ twisted Sh hv R I I K =
      sliceTw Sh hv R I K ≫ sliceChainMap B R I K := by
  unfold sliceTw sliceChainMap twisted
  erw [fixedMap_comp, fixedMap_comp]
  apply ImplicitAtlas.Full.VA.RelativePartial.fixedCongr
  unfold sliceRawMap raw sliceG
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun m =>
    (sliceMap_incl Sh hv I m).symm

variable (h : GA.UnitsAt B.lab R)

theorem relVertex_phi (I : Finset ι) (K : KSet X) (n : ℕ)
    (hN : (chainIndex (chainShift B)).f n = 0) :
    relVertexClass (B.shrink Sh hv) R h I K n hN ≫
        HomologicalComplex.homologyMap ((phi Sh hv R h).app K) 0 =
      HomologicalComplex.homologyMap (twisted Sh hv R I I K) n ≫
        relVertexClass B R h I K n hN := by
  have nat := HomologicalComplex.extendHomologyIso_hom_naturality
    (twisted Sh hv R I I K) (chainIndex (chainShift B)) hN
  have s : ((twistedChains (B.shrink Sh hv) R I I K).extendHomologyIso
          (chainIndex (chainShift B)) hN).inv ≫
        HomologicalComplex.homologyMap (partialMap Sh hv R I I K) 0 =
      HomologicalComplex.homologyMap (twisted Sh hv R I I K) n ≫
        ((twistedChains B R I I K).extendHomologyIso (chainIndex (chainShift B)) hN).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nat
  have t : HomologicalComplex.homologyMap
          (HA.vertexIncl (relDiagram (B.shrink Sh hv) R h K) I) 0 ≫
        HomologicalComplex.homologyMap ((phi Sh hv R h).app K) 0 =
      HomologicalComplex.homologyMap (partialMap Sh hv R I I K) 0 ≫
        HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram B R h K) I) 0 :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f 0)
        (phi_vertex Sh hv R h K I)).trans (HomologicalComplex.homologyMap_comp _ _ _))
  unfold relVertexClass
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun m => _ ≫ m) t).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ _) s).trans (Category.assoc _ _ _))))

theorem zerothMap_zeroKMap {F F' : HA.KComplex R X} {G : HA.CompactModule R X}
    (φ : HA.KArrow F' F) (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (K : KSet X) :
    zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap φ) j) K =
      HomologicalComplex.homologyMap (φ.app K) 0 ≫ zerothMap j K := by
  unfold zerothMap
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F'.obj K).homology 0)).inv ≫
      (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (φ.app K) 0)).f 0 ≫ (j.app K).f 0) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).hom = _
  rw [HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The obstruction spaces are separated (direct proof). -/
theorem t2_obs (L : GA.Labels.{0, 0} ι) (I : Finset ι) : T2Space (GA.E L I) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hxy
  have h0 : 0 < dist (x a) (y a) := dist_pos.2 ha
  have hd : Disjoint (Metric.ball (x a) (dist (x a) (y a) / 2))
      (Metric.ball (y a) (dist (x a) (y a) / 2)) :=
    Metric.ball_disjoint_ball (add_halves (dist (x a) (y a))).le
  exact ⟨(fun z : GA.E L I => z a) ⁻¹' Metric.ball (x a) (dist (x a) (y a) / 2),
    (fun z : GA.E L I => z a) ⁻¹' Metric.ball (y a) (dist (x a) (y a) / 2),
    Metric.isOpen_ball.preimage (continuous_apply a),
    Metric.isOpen_ball.preimage (continuous_apply a),
    Metric.mem_ball_self (half_pos h0), Metric.mem_ball_self (half_pos h0),
    hd.preimage _⟩

/-- The slice chain map commutes with the shrinking on homology classes. -/
theorem sliceClass_natural (I : Finset ι) (K : KSet X) (n : ℕ)
    (c : (sliceChains (B.shrink Sh hv) R I K).homology n) :
    (HomologicalComplex.homologyMap (sliceChainMap B R I K) n).hom
        ((HomologicalComplex.homologyMap (sliceTw Sh hv R I K) n).hom c) =
      (HomologicalComplex.homologyMap (twisted Sh hv R I I K) n).hom
        ((HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K) n).hom c) := by
  have t : HomologicalComplex.homologyMap (sliceTw Sh hv R I K) n ≫
        HomologicalComplex.homologyMap (sliceChainMap B R I K) n =
      HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K) n ≫
        HomologicalComplex.homologyMap (twisted Sh hv R I I K) n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f n)
        (slice_natural Sh hv R I K).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))
  have t' := congrArg (fun f => f.hom c) t
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at t'
  exact t'

/-- The vertex classes commute with the shrinking. -/
theorem relVertex_phi_apply (I : Finset ι) (K : KSet X) (n : ℕ) (hN : (chainIndex (chainShift B)).f n = 0)
    (z : (twistedChains (B.shrink Sh hv) R I I K).homology n) :
    (HomologicalComplex.homologyMap ((phi Sh hv R h).app K) 0).hom
        ((relVertexClass (B.shrink Sh hv) R h I K n hN).hom z) =
      (relVertexClass B R h I K n hN).hom
        ((HomologicalComplex.homologyMap (twisted Sh hv R I I K) n).hom z) := by
  have r := congrArg (fun f => f.hom z) (relVertex_phi Sh hv R h I K n hN)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at r
  exact r

/-- The degree-zero maps of the composed morphism. -/
theorem zerothMap_phi_apply {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (HA.CompactCech.moduleKComplex G))
    (K : KSet X) (z : ((virtualRel (B.shrink Sh hv) R h).obj K).homology 0) :
    (zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) K).hom z =
      (zerothMap j K).hom ((HomologicalComplex.homologyMap ((phi Sh hv R h).app K) 0).hom z) := by
  have r := congrArg (fun f => f.hom z) (zerothMap_zeroKMap (R := R) (phi Sh hv R h) j K)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at r
  exact r

/-- The value on slice classes is transported by the shrinking. -/
theorem value_shrink {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (HA.CompactCech.moduleKComplex G))
    (I : Finset ι) (K : KSet X) (n : ℕ) (hN : (chainIndex (chainShift B)).f n = 0)
    (c : (sliceChains (B.shrink Sh hv) R I K).homology n) :
    (zerothMap j K).hom ((relVertexClass B R h I K n hN).hom
        ((HomologicalComplex.homologyMap (sliceChainMap B R I K) n).hom
          ((HomologicalComplex.homologyMap (sliceTw Sh hv R I K) n).hom c))) =
      (zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) K).hom
        ((relVertexClass (B.shrink Sh hv) R h I K n hN).hom
          ((HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K) n).hom c)) :=
  (congrArg (fun a => (zerothMap j K).hom ((relVertexClass B R h I K n hN).hom a))
      (sliceClass_natural Sh hv R I K n c)).trans
    ((congrArg (fun a => (zerothMap j K).hom a)
        (relVertex_phi_apply Sh hv R h I K n hN _).symm).trans (zerothMap_phi_apply Sh hv R h j K _).symm)

/-- Composites of chain maps on homology classes. -/
theorem hmc {C D E : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (g : D ⟶ E) (n : ℕ)
    (x : C.homology n) :
    (HomologicalComplex.homologyMap (f ≫ g) n).hom x =
      (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom x) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

/-- The local class of the pushed slice class is the pushed local class. -/
theorem slice_eval_push (I : Finset ι) (K : KSet X)
    (z : SliceSpace (B.shrink Sh hv) I) (z' : SliceSpace B I)
    (hz : z ∈ sliceSupport (B.shrink Sh hv) I K) (hz' : z' ∈ sliceSupport B I K)
    (hfg : Set.MapsTo (sliceIncl Sh hv I) {z}ᶜ {z'}ᶜ)
    (hgz : sliceIncl Sh hv I z = z') (ω : GA.ObsLine B.lab Finset.univ R) (n : ℕ)
    (c : (sliceChains (B.shrink Sh hv) R I K).homology n) :
    (HomologicalComplex.homologyMap
        (evalChains B.lab Finset.univ _ (sliceChainAct B R I K) ω ≫
          toPoint (sliceSupport B I K) z' hz') n).hom
        ((HomologicalComplex.homologyMap (sliceTw Sh hv R I K) n).hom c) =
      (HomologicalComplex.homologyMap (HA.pairMap R _ _ (sliceIncl Sh hv I) hfg) n).hom
        ((HomologicalComplex.homologyMap
          (evalChains B.lab Finset.univ _ (sliceChainAct (B.shrink Sh hv) R I K) ω ≫
            toPoint (sliceSupport (B.shrink Sh hv) I K) z hz) n).hom c) := by
  have e1 := Coh.hm_eval_fixedMap R B.lab Finset.univ _
    (sliceChainAct (B.shrink Sh hv) R I K) _ (sliceChainAct B R I K) (sliceG Sh hv R I K)
    (sliceG_equivariant Sh hv R I K) ω n c
  have e2 : sliceG Sh hv R I K ≫ toPoint (sliceSupport B I K) z' hz' =
      toPoint (sliceSupport (B.shrink Sh hv) I K) z hz ≫
        HA.pairMap R _ _ (sliceIncl Sh hv I) hfg := by
    unfold sliceG toPoint
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun _ => rfl
  exact (hmc R _ _ n _).trans
    ((congrArg (HomologicalComplex.homologyMap (toPoint (sliceSupport B I K) z' hz') n).hom
        e1).trans
      ((hmc R _ _ n _).symm.trans
        ((congrArg (fun m : HA.singularPair R (sliceSupport (B.shrink Sh hv) I K)ᶜ ⟶
              HA.singularPair R ({z'}ᶜ : Set (SliceSpace B I)) =>
            (HomologicalComplex.homologyMap m n).hom
            ((HomologicalComplex.homologyMap (evalChains B.lab Finset.univ _
              (sliceChainAct (B.shrink Sh hv) R I K) ω) n).hom c)) e2).trans
          ((hmc R _ _ n _).trans
            (congrArg (HomologicalComplex.homologyMap
              (HA.pairMap R _ _ (sliceIncl Sh hv I) hfg) n).hom (hmc R _ _ n c).symm)))))

/-- The frames of the shrunken atlas are pushed to those of the original one. -/
theorem chart_frames (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification B R O)
    (e' : GA.OrientationIdentification (B.shrink Sh hv) R O)
    (hF : FramesShrink B R O Sh hv e e') (I : Finset ι) (x : X)
    (y : (B.shrink Sh hv).Regular I)
    (p : GA.Foot (B.shrink Sh hv).transitions ∅ I y.val ((B.shrink Sh hv).base x))
    (p₀ : GA.Foot B.transitions ∅ I (Functional.Shr.g (Sh := Sh) (hv := hv) I y).val (B.base x))
    (hy : y.val ∉ (B.shrink Sh hv).charts.bd I)
    (hy' : (Functional.Shr.g (Sh := Sh) (hv := hv) I y).val ∉ B.charts.bd I)
    (s : O.fiber x) (w : GA.ObsLine B.lab I R) :
    (eqToHom (GA.chartLine_of_not_bd B I (Functional.Shr.g (Sh := Sh) (hv := hv) I y) hy' R)).hom
        (e I x (Functional.Shr.g (Sh := Sh) (hv := hv) I y) p₀ s w) =
      HA.pointMap R y (Functional.Shr.g (Sh := Sh) (hv := hv) I y) (GA.regDim B I)
        (Functional.Shr.g (Sh := Sh) (hv := hv) I) (Functional.Shr.g_mapsTo I y)
        ((eqToHom (GA.chartLine_of_not_bd (B.shrink Sh hv) I y hy R)).hom
          (e' I x y p s w)) := by
  have fr := hF I (Functional.Shr.g (Sh := Sh) (hv := hv) I) (Functional.Shr.g_injective I)
    (fun z => Functional.Shr.g_bd I z) rfl (fun _ => rfl) x y p p₀ s w
  rw [← fr]
  unfold chartPush
  rw [dif_neg hy]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  refine (Functional.Shr.eqToHom_cancel _ _).trans ?_
  rfl

variable (O : GA.OrientationSystem X R)

/-- Shrinking preserves the local formula. -/
theorem formula_shrink (u : GA.NormalProductLaws B R)
    (u' : GA.NormalProductLaws (B.shrink Sh hv) R) (e : GA.OrientationIdentification B R O)
    (e' : GA.OrientationIdentification (B.shrink Sh hv) R O)
    (hF : FramesShrink B R O Sh hv e e')
    (j : HA.KArrow (HA.degreeZero (virtualRel B R h)) (orientationComplex O B.boundary))
    (hj : PointFormula B R h O u e j) :
    PointFormula (B.shrink Sh hv) R h O u' e'
      (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) := by
  intro I K x hx y p hy hN c w v
  have p₀ : GA.Foot B.transitions ∅ I (Functional.Shr.g (Sh := Sh) (hv := hv) I y).val
      (B.base x) := Functional.Shr.down I x y p
  have key := hj I K x hx (Functional.Shr.g (Sh := Sh) (hv := hv) I y) p₀ hy hN
    ((HomologicalComplex.homologyMap (sliceTw Sh hv R I K)
      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c) w v
  have val := value_shrink Sh hv R h j I K (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) hN c
  have chart := chart_frames Sh hv R O e e' hF I x y p p₀ hy hy
    ((valueAt O B.boundary K x hx).hom
      ((zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) K).hom
        ((relVertexClass (B.shrink Sh hv) R h I K
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) hN).hom
          ((HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K)
            (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c)))) w
  have hvid : HA.pointMap R (0 : GA.E B.lab (Finset.univ \ I)) 0
      (GA.dimE B.lab (Finset.univ \ I)) (ContinuousMap.id _) (fun _ hz => hz) v = v :=
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id _ _ _ _ (fun _ => rfl) _ v
  have hfg : Set.MapsTo (sliceIncl Sh hv I)
      {((y, (0 : GA.E B.lab (Finset.univ \ I))) : SliceSpace (B.shrink Sh hv) I)}ᶜ
      {((Functional.Shr.g (Sh := Sh) (hv := hv) I y, (0 : GA.E B.lab (Finset.univ \ I))) :
        SliceSpace B I)}ᶜ := by
    intro z hz hc
    refine hz (Set.mem_singleton_iff.mpr ?_)
    have hc' := Set.mem_singleton_iff.mp hc
    have h1 : Functional.Shr.g (Sh := Sh) (hv := hv) I z.1 =
        Functional.Shr.g (Sh := Sh) (hv := hv) I y := congrArg Prod.fst hc'
    have h2 : z.2 = 0 := congrArg Prod.snd hc'
    exact Prod.ext (Functional.Shr.g_injective I h1) h2
  have cross := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural (R := R) u.leibniz
    y (0 : GA.E B.lab (Finset.univ \ I)) (Functional.Shr.g (Sh := Sh) (hv := hv) I y)
    (0 : GA.E B.lab (Finset.univ \ I)) (Functional.Shr.g (Sh := Sh) (hv := hv) I)
    (ContinuousMap.id (GA.E B.lab (Finset.univ \ I))) (Functional.Shr.g_mapsTo I y)
    (fun _ hz => hz) hfg (GA.regDim B I) (GA.dimE B.lab (Finset.univ \ I))
    ((eqToHom (GA.chartLine_of_not_bd (B.shrink Sh hv) I y hy R)).hom
      (e' I x y p ((valueAt O B.boundary K x hx).hom
        ((zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) K).hom
          ((relVertexClass (B.shrink Sh hv) R h I K
              (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) hN).hom
            ((HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K)
              (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c)))) w)) v
  have lhs := slice_eval_push Sh hv R I K (y, 0)
    (Functional.Shr.g (Sh := Sh) (hv := hv) I y, 0) (slice_point_mem (B.shrink Sh hv) I K x hx y p)
    (slice_point_mem B I K x hx (Functional.Shr.g (Sh := Sh) (hv := hv) I y) p₀) hfg rfl
    (obsCross B R u I w v) (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) c
  have hopen : IsOpenEmbedding (sliceIncl Sh hv I) :=
    (Functional.Shr.g_openEmbedding (Sh := Sh) (hv := hv) I).prodMap IsOpenEmbedding.id
  haveI h1 : T2Space (B.Regular I) := inferInstanceAs (T2Space {p // p ∈ B.charts.reg I})
  haveI h2 : T2Space (GA.E B.lab (Finset.univ \ I)) := t2_obs B.lab _
  haveI h3 : T2Space (SliceSpace B I) := @Prod.t2Space (B.Regular I)
    (GA.E B.lab (Finset.univ \ I)) _ h1 _ h2
  have inj := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective (R := R)
    (sliceIncl Sh hv I) hopen (y, 0) (Functional.Shr.g (Sh := Sh) (hv := hv) I y, 0) rfl
    (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) hfg).1
  exact inj (lhs.symm.trans (key.trans
    ((congrArg (fun a => HA.pointCross R u.leibniz
        (Functional.Shr.g (Sh := Sh) (hv := hv) I y) (0 : GA.E B.lab (Finset.univ \ I))
        (GA.regDim B I) (GA.dimE B.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_not_bd B I (Functional.Shr.g (Sh := Sh) (hv := hv) I y) hy R)).hom
          (e I x (Functional.Shr.g (Sh := Sh) (hv := hv) I y) p₀
            ((valueAt O B.boundary K x hx).hom a) w) ⊗ₜ[R] v)) val).trans
      ((congrArg (fun b => HA.pointCross R u.leibniz
          (Functional.Shr.g (Sh := Sh) (hv := hv) I y) (0 : GA.E B.lab (Finset.univ \ I))
          (GA.regDim B I) (GA.dimE B.lab (Finset.univ \ I)) (b ⊗ₜ[R] v)) chart).trans
        ((congrArg (fun b => HA.pointCross R u.leibniz
          (Functional.Shr.g (Sh := Sh) (hv := hv) I y) (0 : GA.E B.lab (Finset.univ \ I))
          (GA.regDim B I) (GA.dimE B.lab (Finset.univ \ I))
          (HA.pointMap R y (Functional.Shr.g (Sh := Sh) (hv := hv) I y) (GA.regDim B I)
            (Functional.Shr.g (Sh := Sh) (hv := hv) I) (Functional.Shr.g_mapsTo I y)
            ((eqToHom (GA.chartLine_of_not_bd (B.shrink Sh hv) I y hy R)).hom
              (e' I x y p ((valueAt O B.boundary K x hx).hom
                ((zerothMap (HA.KArrow.comp (HA.CompactCech.zeroKMap (phi Sh hv R h)) j) K).hom
                  ((relVertexClass (B.shrink Sh hv) R h I K
                      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I)) hN).hom
                    ((HomologicalComplex.homologyMap (sliceChainMap (B.shrink Sh hv) R I K)
                      (GA.regDim B I + GA.dimE B.lab (Finset.univ \ I))).hom c)))) w))
            ⊗ₜ[R] b)) hvid).symm.trans cross.symm)))))

end Transport

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shc
