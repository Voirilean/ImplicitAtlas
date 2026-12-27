import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Identify
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Point
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# The local formula for the restricted identification

The restriction of the identification of a disjoint union to one piece satisfies the local formula
of that piece, hence is its identification.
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

variable [Fintype ι]
variable (OA : GA.OrientationSystem X R) (OC : GA.OrientationSystem Z R)
  (θ : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).Hom
    (HA.directOpen A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)))
variable (φ : ∀ x, OC.fiber (A.j x) →ₗ[R] OA.fiber x)
  (hφ : ∀ (U : Opens Z) (x : X) (hx : A.j x ∈ U)
    (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U),
    φ x (HA.openGerm OC.openModule U (A.j x) hx
        (a : VA.vanishingSubmodule OC (GA.Atlas.ofPre S hS).boundary U).1) =
      HA.openGerm OA.openModule (Opens.comap A.j U) x hx
        ((θ.app (op U)).hom a :
          VA.vanishingSubmodule OA (GA.Atlas.ofPre P hP).boundary (Opens.comap A.j U)).1)
variable (h : GA.UnitsAt lab R)
  (jC : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre S hS) R h))
    (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary))
variable (uA : GA.NormalProductLaws (GA.Atlas.ofPre P hP) R)
  (uC : GA.NormalProductLaws (GA.Atlas.ofPre S hS) R)
  (eA : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R OA)
  (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)

theorem formula_step (hL : A.FramesPiece hP hS OA OC φ eA eC) (I : Finset ι) (x : X)
    (y : (GA.Atlas.ofPre P hP).Regular I)
    (p : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I y.val ((GA.Atlas.ofPre P hP).base x))
    (hy : y.val ∉ (GA.Atlas.ofPre P hP).charts.bd I)
    (p' : GA.Foot (GA.Atlas.ofPre S hS).transitions ∅ I (A.reg hP hS I y).val
      ((GA.Atlas.ofPre S hS).base (A.j x)))
    (hy' : (A.reg hP hS I y).val ∉ (GA.Atlas.ofPre S hS).charts.bd I)
    (s : OC.fiber (A.j x)) (w : GA.ObsLine lab I R) (v : GA.ObsLine lab (Finset.univ \ I) R)
    (hm : Set.MapsTo (A.sliceIncl hP hS I)
      {(y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ
      {(A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ)
    (a : HA.pointH R (y, (0 : GA.E lab (Finset.univ \ I)))
      (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I)))
    (b : HA.pointH R (A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))
      (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I)))
    (hsq : b = (HomologicalComplex.homologyMap
      (HA.pairMap R {(y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ
        {(A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ (A.sliceIncl hP hS I) hm)
      (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I))).hom a)
    (hC : b = HA.pointCross R uC.leibniz (A.reg hP hS I y) (0 : GA.E lab (Finset.univ \ I))
      (GA.regDim (GA.Atlas.ofPre P hP) I) (GA.dimE lab (Finset.univ \ I))
      ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) hy' R)).hom
        (eC I (A.j x) (A.reg hP hS I y) p' s w) ⊗ₜ[R] v)) :
    a = HA.pointCross R uA.leibniz y (0 : GA.E lab (Finset.univ \ I))
      (GA.regDim (GA.Atlas.ofPre P hP) I) (GA.dimE lab (Finset.univ \ I))
      ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom
        (eA I x y p (φ x s) w) ⊗ₜ[R] v) := by
  have hreg : Set.MapsTo (A.reg hP hS I) {y}ᶜ {A.reg hP hS I y}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ (A.reg_injective hP hS I) y (A.reg hP hS I y) rfl
  have hid : Set.MapsTo (ContinuousMap.id (GA.E lab (Finset.univ \ I)))
      {(0 : GA.E lab (Finset.univ \ I))}ᶜ {(0 : GA.E lab (Finset.univ \ I))}ᶜ := fun _ hz => hz
  have hpid : ∀ (n : ℕ) (b : HA.pointH R (0 : GA.E lab (Finset.univ \ I)) n),
      HA.pointMap R (0 : GA.E lab (Finset.univ \ I)) 0 n
        (ContinuousMap.id (GA.E lab (Finset.univ \ I))) hid b = b := by
    intro n b
    unfold HA.pointMap
    rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
    rfl
  have cross := HA.Impl.LocalCross.pointCross_natural R uA.leibniz y
    (0 : GA.E lab (Finset.univ \ I)) (A.reg hP hS I y) (0 : GA.E lab (Finset.univ \ I))
    (A.reg hP hS I) (ContinuousMap.id _) hreg hid hm
    (GA.regDim (GA.Atlas.ofPre P hP) I) (GA.dimE lab (Finset.univ \ I))
  have hsq' : b = HA.pointMap R (y, (0 : GA.E lab (Finset.univ \ I)))
      (A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))
      (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I))
      (A.sliceIncl hP hS I) hm a := hsq
  have frame := (congrArg
    (fun z => (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) hy' R)).hom z)
    (hL I x y p p' s w)).trans (A.chartPush_not_bd hP hS R I y hy hy' hreg (eA I x y p (φ x s) w))
  have hC1 := hC.trans (congrArg (fun z => HA.pointCross R uC.leibniz (A.reg hP hS I y)
    (0 : GA.E lab (Finset.univ \ I)) (GA.regDim (GA.Atlas.ofPre P hP) I)
    (GA.dimE lab (Finset.univ \ I)) (z ⊗ₜ[R] v)) frame)
  have cross' := cross ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom
    (eA I x y p (φ x s) w)) v
  have h1 : T2Space ((GA.Atlas.ofPre S hS).charts.space I) :=
    (GA.Atlas.ofPre S hS).charts.hausdorff I
  have h2 : T2Space ((GA.Atlas.ofPre S hS).Regular I) := by
    haveI := h1
    exact inferInstance
  have h3 : T2Space (GA.E lab (Finset.univ \ I)) := Shc.t2_obs lab (Finset.univ \ I)
  have hT : T2Space (VA.SliceSpace (GA.Atlas.ofPre S hS) I) := by
    haveI := h2
    haveI := h3
    exact inferInstanceAs (T2Space ((GA.Atlas.ofPre S hS).Regular I × GA.E lab (Finset.univ \ I)))
  have oe : Topology.IsOpenEmbedding (A.sliceIncl hP hS I) :=
    (A.reg_openEmbedding hP hS I).prodMap IsOpenEmbedding.id
  have hinj : Function.Injective (HA.pointMap R
      (y, (0 : GA.E lab (Finset.univ \ I)))
      (A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))
      (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I))
      (A.sliceIncl hP hS I) hm) :=
    (@HA.Impl.LocalCross.pointMap_bijective R _ _ _ _ _ hT (A.sliceIncl hP hS I) oe
      (y, (0 : GA.E lab (Finset.univ \ I))) (A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I))) rfl _ hm).1
  refine hinj (hsq'.symm.trans (hC1.trans ?_))
  refine Eq.trans ?_ cross'.symm
  exact congrArg (fun z => HA.pointCross R uA.leibniz (A.reg hP hS I y)
    (0 : GA.E lab (Finset.univ \ I)) (GA.regDim (GA.Atlas.ofPre P hP) I)
    (GA.dimE lab (Finset.univ \ I))
    (HA.pointMap R y (A.reg hP hS I y) (GA.regDim (GA.Atlas.ofPre P hP) I) (A.reg hP hS I) hreg
      ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom
        (eA I x y p (φ x s) w)) ⊗ₜ[R] z)) (hpid _ v).symm

include hφ in
theorem pointFormula_jres
    (hjC : VA.IsRelativeOrientationIdentification (GA.Atlas.ofPre S hS) R h OC uC eC jC)
    (hL : A.FramesPiece hP hS OA OC φ eA eC) :
    Shc.PointFormula (GA.Atlas.ofPre P hP) R h OA uA eA (A.jres hP hS OA OC θ h jC) := by
  intro I L x hx y p hy hN c w v
  have p' := A.reg_foot hP hS I x y p
  have hy' : (A.reg hP hS I y).val ∉ (GA.Atlas.ofPre S hS).charts.bd I :=
    fun h' => hy ((A.reg_bd hP hS I y).mpr h')
  have hx' : A.j x ∈ (A.img L).1 := Set.mem_image_of_mem A.j hx
  have hC := hjC.2 I (A.img L) (A.j x) hx' (A.reg hP hS I y) p' hy' hN
    ((HomologicalComplex.homologyMap (A.sliceIn R hP hS I L) _).hom c) w v
  have hm : Set.MapsTo (A.sliceIncl hP hS I)
      {(y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ
      {(A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I)))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured (A.sliceIncl hP hS I)
      (fun a b hab => Prod.ext (A.reg_injective hP hS I (congrArg (fun q => q.1) hab :))
        (congrArg (fun q => q.2) hab :))
      (y, (0 : GA.E lab (Finset.univ \ I))) (A.reg hP hS I y, (0 : GA.E lab (Finset.univ \ I))) rfl
  have chain := A.slice_eval (R := R) hP hS uA uC I L x hx hx' y p p' w v hm
  have e3 := hom_square _ _ _ _ chain
    (GA.regDim (GA.Atlas.ofPre P hP) I + GA.dimE lab (Finset.univ \ I)) c
  have step := A.formula_step hP hS OA OC φ uA uC eA eC hL I x y p hy p' hy' _ w v hm _ _ e3 hC
  have hv := A.value_slice hP hS OA OC θ φ hφ h jC I L x hx hx' _ hN c
  refine step.trans (congrArg (fun t => HA.pointCross R uA.leibniz y
    (0 : GA.E lab (Finset.univ \ I)) (GA.regDim (GA.Atlas.ofPre P hP) I)
    (GA.dimE lab (Finset.univ \ I))
    ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom
      (eA I x y p t w) ⊗ₜ[R] v)) hv.symm)

include hφ in
/-- The identification of the union restricts to that of the piece. -/
theorem jres_eq (hlo : GA.LocallyOrientable (GA.Atlas.ofPre P hP))
    (he : GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R OA eA)
    (jA : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre P hP) R h))
      (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary))
    (hjA : VA.IsRelativeOrientationIdentification (GA.Atlas.ofPre P hP) R h OA uA eA jA)
    (hjC : VA.IsRelativeOrientationIdentification (GA.Atlas.ofPre S hS) R h OC uC eC jC)
    (hL : A.FramesPiece hP hS OA OC φ eA eC) :
    A.jres hP hS OA OC θ h jC = jA :=
  Shc.formula_unique (GA.Atlas.ofPre P hP) R h OA uA eA hlo he _ _
    (A.pointFormula_jres hP hS OA OC θ φ hφ h jC uA uC eA eC hjC hL) hjA.2 hjA.1

include hφ in
/-- The identification of the piece after projecting is the restriction of that of the union. -/
theorem zerothMap_rho {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Q : GA.PreAtlas Y lab} (B : Piece Q S) (hQ : Q.Valid d) (W : Splits A B)
    (hlo : GA.LocallyOrientable (GA.Atlas.ofPre P hP))
    (he : GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R OA eA)
    (jA : HA.KArrow (HA.degreeZero (VA.virtualRel (GA.Atlas.ofPre P hP) R h))
      (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary))
    (hjA : VA.IsRelativeOrientationIdentification (GA.Atlas.ofPre P hP) R h OA uA eA jA)
    (hjC : VA.IsRelativeOrientationIdentification (GA.Atlas.ofPre S hS) R h OC uC eC jC)
    (hL : A.FramesPiece hP hS OA OC φ eA eC) (K : KSet Z) :
    HomologicalComplex.homologyMap (A.rho B hP hQ hS R h W K) 0 ≫ VA.zerothMap jA (A.pre K) =
      VA.zerothMap jC K ≫ A.sig0 hP hS OA OC θ K := by
  rw [← A.jres_eq hP hS OA OC θ φ hφ h jC uA uC eA eC hlo he jA hjA hjC hL, A.zerothMap_jres]
  unfold eta
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, A.rho_inc B hP hQ hS R h W K,
    ← A.res_sig hP hS OA OC θ K]
  exact (reassoc_of% (AbsoluteRelative.zerothMap_res jC K (A.img (A.pre K))
    (A.img_pre_sub K))) _

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Piece
end
