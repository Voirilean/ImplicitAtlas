import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Unique

/-!
# Slice representatives with their cycle conditions
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

section Generic

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)
  (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

include φ he hlo hja in
/-- At an interior regular point, every relative class of the point has a slice
representative. -/
theorem exists_rel_rep' (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (z : ((virtualRel A R h).obj (pointK x)).cycles 0) :
    ∃ (hN : (chainIndex (chainShift A)).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (b : (sliceChains A R I (pointK x)).X
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
      (zc : ((partialRel A R I I).obj (pointK x)).cycles 0),
      (twistedChains A R I I (pointK x)).d (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
        ((ComplexShape.down ℕ).next (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
        (((sliceChainMap A R I (pointK x)).f _).hom b) = 0 ∧
      (((partialRel A R I I).obj (pointK x)).iCycles 0).hom zc =
        (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f _).hom b)) ∧
      (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z =
        (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0).hom
            zc) ∧
      ∀ (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
        ∃ ζ : (slicePair A R I y).cycles (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)),
          ((slicePair A R I y).iCycles
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
            ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
                (obsCross A R u I w v) ≫
              toPoint (sliceSupport A I (pointK x)) (y, 0)
                (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom b := by
  have hx : x ∉ A.boundary := fun hx =>
    hy ((A.compatible.2.2.2.2.2.2 ∅ I y.val (A.base x) p).2 hx)
  have hKx : ∀ z ∈ (pointK x).1, z ∉ A.boundary := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hx
  have hyI : x ∈ A.regularImage I := ⟨y.val, y.property, p⟩
  have hv := Pair.Squares.vertex_bijective A R h O hlo u e he ja hja I x hyI
  have hN := Pair.Squares.chainDeg_zero A I y
  obtain ⟨w0, hw⟩ := hv.2 (HomologicalComplex.homologyMap
    ((virtualIncl A R h).app (pointK x)) 0
      ((((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z))
  obtain ⟨m, hm⟩ := (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.PI_bijective
    A R I I (pointK x) hKx).2 w0
  have hzm : (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z =
      HomologicalComplex.homologyMap
        (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 m := by
    apply (Pair.Squares.incl_bijective A R h φ (pointK x) hKx).1
    have hvi := congrArg (fun f => HomologicalComplex.homologyMap f 0)
      (virtualIncl_vertex A R h (pointK x) I)
    simp only [HomologicalComplex.homologyMap_comp] at hvi
    have h1 := ConcreteCategory.congr_hom hvi m
    refine hw.symm.trans (Eq.trans ?_ h1.symm)
    exact congrArg (HomologicalComplex.homologyMap
      (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0) hm.symm
  have hqi := ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι d A R) h hlo I (pointK x)).1
  have hb1 : Function.Bijective (HomologicalComplex.homologyMap (sliceChainMap A R I (pointK x))
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))) := by
    haveI := hqi
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (sliceChainMap A R I (pointK x))
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
  obtain ⟨c, hc⟩ := hb1.2 (((twistedChains A R I I (pointK x)).extendHomologyIso
    (chainIndex (chainShift A)) hN).hom m)
  obtain ⟨b, hb, rfl⟩ := DiagPoint.cls_surj _ _ c
  have hminv : ((twistedChains A R I I (pointK x)).extendHomologyIso
      (chainIndex (chainShift A)) hN).inv
        (HomologicalComplex.homologyMap (sliceChainMap A R I (pointK x)) _
          (DiagPoint.cls _ _ b hb)) = m := by
    rw [hc]
    exact ((twistedChains A R I I (pointK x)).extendHomologyIso
      (chainIndex (chainShift A)) hN).hom_inv_id_apply m
  obtain ⟨zc, hzc1, hzc2⟩ := Stokes.ext_inv_cls (twistedChains A R I I (pointK x))
    (chainShift A) _ hN _ (DiagPoint.map_cycle _ _ (sliceChainMap A R I (pointK x)) b hb)
  have hmzc : m = (((partialRel A R I I).obj (pointK x)).homologyπ 0) zc := by
    refine hminv.symm.trans (Eq.trans ?_ hzc2)
    exact congrArg _ (DiagPoint.map_cls _ _ (sliceChainMap A R I (pointK x)) b hb
      (DiagPoint.map_cycle _ _ _ b hb))
  refine ⟨hN, b, zc, DiagPoint.map_cycle _ _ (sliceChainMap A R I (pointK x)) b hb, hzc1, ?_, ?_⟩
  · refine hzm.trans ?_
    refine Eq.trans ?_ (LongExact.map_π (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 zc)
    exact congrArg _ hmzc
  · intro w v
    let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
        (obsCross A R u I w v) ≫
      toPoint (sliceSupport A I (pointK x)) (y, 0)
        (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)
    exact lift_cycle (slicePair A R I y) _ (fx.f _ b) (DiagPoint.map_cycle _ _ fx b hb)

end Generic

/-- A chain whose extension is a cochain cocycle is a chain cycle. -/
theorem cycle_of_ext {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (s : ℤ)
    (n : ℕ) (hN : (ImplicitAtlas.chainIndex s).f n = 0) (u : C.X n)
    (hu : ((C.extend (ImplicitAtlas.chainIndex s)).d 0 1).hom
      ((C.extendXIso (ImplicitAtlas.chainIndex s) hN).inv.hom u) = 0) :
    (C.d n ((ComplexShape.down ℕ).next n)).hom u = 0 := by
  cases n with
  | zero =>
    rw [C.shape 0 _ (by simp)]
    rfl
  | succ m =>
    rw [ChainComplex.next_nat_succ]
    have hm : (ImplicitAtlas.chainIndex s).f m = 1 := by
      change s - (m : ℤ) = 1
      change s - ((m + 1 : ℕ) : ℤ) = 0 at hN
      push_cast at hN
      omega
    rw [HomologicalComplex.extend_d_eq C (ImplicitAtlas.chainIndex s) hN hm] at hu
    have h1 : ∀ a, (C.extendXIso (ImplicitAtlas.chainIndex s) hN).hom.hom
        ((C.extendXIso (ImplicitAtlas.chainIndex s) hN).inv.hom a) = a := fun a =>
      ConcreteCategory.congr_hom (C.extendXIso (ImplicitAtlas.chainIndex s) hN).inv_hom_id a
    have h2 : ∀ a, (C.extendXIso (ImplicitAtlas.chainIndex s) hm).hom.hom
        ((C.extendXIso (ImplicitAtlas.chainIndex s) hm).inv.hom a) = a := fun a =>
      ConcreteCategory.congr_hom (C.extendXIso (ImplicitAtlas.chainIndex s) hm).inv_hom_id a
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h1] at hu
    have h3 := congrArg (C.extendXIso (ImplicitAtlas.chainIndex s) hm).hom.hom hu
    rwa [h2, map_zero] at h3

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
