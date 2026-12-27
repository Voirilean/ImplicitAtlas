import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueSection

/-!
# Interior slice representatives of a cone cycle
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)

variable (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
  (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

include hja in
/-- At an interior regular point, slice representatives of `W` read the section of `W`. -/
theorem key_interior (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (hN : (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
    (b : (sliceChains A R I (pointK x)).X
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0)
    (hWx : (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f _).hom b)))
    (hres : (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx)
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (ζ : (slicePair A R I y).cycles (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (hζ : ((slicePair A R I y).iCycles
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport A I (pointK x)) (y, 0)
              (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom b) :
    ((slicePair A R I y).homologyπ
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
      HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
          (e I x y p (valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
            (coneSection A R h φ O ja W)) w) ⊗ₜ[R] v) := by
  have hx : x ∉ A.boundary := fun hx =>
    hy ((A.compatible.2.2.2.2.2.2 ∅ I y.val (A.base x) p).2 hx)
  have hKx : ∀ z ∈ (pointK x).1, z ∉ A.boundary := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hx
  let C := HA.cone ((virtualBoundaryArrow A R h).app (pointK x))
  let eb := ((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
    (((sliceChainMap A R I (pointK x)).f _).hom b)
  have h1 : (C.iCycles 0 Wx).1 = 0 :=
    (Pair.Squares.bd_subsingleton A R h (pointK x) hKx (0 + 1)).elim _ _
  let z0 : ((partialAbs A R I I).obj (pointK x)).X 0 :=
    (((0 : ((boundaryK A R I I).obj (pointK x)).X (0 + 1)), eb) :
      ((boundaryK A R I I).obj (pointK x)).X (0 + 1) ×
        ((partialRel A R I I).obj (pointK x)).X 0)
  have h2 : ((φ.iso (pointK x)).hom.f 0).hom
      (((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0).hom z0) = C.iCycles 0 Wx := by
    refine (φ.vertex I (pointK x) 0 0 eb).trans ?_
    refine Prod.ext ?_ ?_
    · exact (map_zero _).trans h1.symm
    · exact hWx.symm
  have h3 : ((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0).hom z0 =
      ((φ.iso (pointK x)).inv.f 0).hom (C.iCycles 0 Wx) := by
    rw [← h2]
    have := congrArg (fun f => f.f 0) (φ.iso (pointK x)).hom_inv_id
    exact (ConcreteCategory.congr_hom this _).symm
  have h4 : ((partialAbs A R I I).obj (pointK x)).d 0 (0 + 1) z0 = 0 := by
    apply ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.vertexIncl_injective
      (F := absDiagram A R h (pointK x)) I (0 + 1)
    rw [map_zero]
    refine (LongExact.u_d (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 (0 + 1) z0).symm.trans
      ?_
    rw [h3]
    refine (LongExact.u_d (φ.iso (pointK x)).inv 0 (0 + 1) _).trans ?_
    have hd : C.d 0 (0 + 1) (C.iCycles 0 Wx) = 0 := LongExact.d_iCycles_apply _ _ _
    exact (congrArg _ hd).trans (map_zero _)
  obtain ⟨zP, hzP⟩ := LongExact.exists_cycle (C := (partialAbs A R I I).obj (pointK x)) 0 (0 + 1)
    rfl z0 h4
  have h5 : HomologicalComplex.homologyMap
        (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0
          (((partialAbs A R I I).obj (pointK x)).homologyπ 0 zP) =
      absClass A R h φ (pointK x) (C.homologyπ 0 Wx) := by
    have hc : HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP =
        HomologicalComplex.cyclesMap (φ.iso (pointK x)).inv 0 Wx := by
      apply LongExact.iCycles_injective 0
      refine (LongExact.iCycles_map (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP).trans ?_
      refine Eq.trans ?_ (LongExact.iCycles_map (φ.iso (pointK x)).inv 0 Wx).symm
      exact (congrArg _ hzP).trans h3
    refine (LongExact.map_π _ 0 zP).trans ((congrArg _ hc).trans ?_)
    exact (LongExact.map_π (φ.iso (pointK x)).inv 0 Wx).symm
  have habs := hja.2.1 I (pointK x) _ hN zP 0 b hzP x (Set.mem_singleton x) y p hy rfl w v ζ b
    HEq.rfl hζ
  rw [valueAt_coneSection A R h φ O ja W x Wx hres]
  refine habs.trans ?_
  congr 4
  exact congrArg (fun t => e I x y p (valueAt O ∅ (pointK x) x (Set.mem_singleton x)
    (zerothMap ja (pointK x) t))) h5

include he hlo hja φ in
/-- At an interior regular point, `W` has a slice representative. -/
theorem exists_interior (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I) :
    ∃ (hN : (chainIndex (chainShift A)).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (b : (sliceChains A R I (pointK x)).X
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f _).hom b)) ∧
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx ∧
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
  let res := HomologicalComplex.homologyMap
    ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
      (Set.subset_univ _)) 0 (((HA.cone ((virtualBoundaryArrow A R h).app
        ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W)
  obtain ⟨z, hz⟩ := (Pair.Squares.incl_bijective A R h φ (pointK x) hKx).2
    (absClass A R h φ (pointK x) res)
  obtain ⟨w0, hw⟩ := hv.2 (HomologicalComplex.homologyMap
    ((virtualIncl A R h).app (pointK x)) 0 z)
  obtain ⟨m, hm⟩ := (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.PI_bijective
    A R I I (pointK x) hKx).2 w0
  have hzm : z = HomologicalComplex.homologyMap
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
  let ι0 := (HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app (pointK x)
  let zv := HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 zc
  let Wx := HomologicalComplex.cyclesMap ι0 0 zv
  refine ⟨hN, b, Wx, ?_, ?_, ?_⟩
  · have h1 : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0) Wx =
        ι0.f 0 ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0
          (((partialRel A R I I).obj (pointK x)).iCycles 0 zc)) :=
      (LongExact.iCycles_map ι0 0 zv).trans
        (congrArg _ (LongExact.iCycles_map _ 0 zc))
    have h2 := h1.trans (HA.coneIncl_apply ((virtualBoundaryArrow A R h).app (pointK x)) 0 _)
    exact (congrArg Prod.snd h2).trans
      (congrArg (fun t => ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom t) hzc1)
  · have h1 : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0 Wx =
        HomologicalComplex.homologyMap ι0 0 z := by
      refine (LongExact.map_π ι0 0 zv).symm.trans (congrArg _ ?_)
      refine (LongExact.map_π (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 zc).symm.trans ?_
      exact (congrArg _ hmzc.symm).trans hzm.symm
    refine Eq.trans ?_ h1.symm
    have h2 : res = HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0
        (HomologicalComplex.homologyMap ((virtualIncl A R h).app (pointK x)) 0 z) :=
      (absClass_inv A R h φ (pointK x) res).symm.trans (congrArg _ hz.symm)
    have h3 := congrArg (fun f => HomologicalComplex.homologyMap f 0) (φ.incl (pointK x))
    simp only [HomologicalComplex.homologyMap_comp] at h3
    exact h2.trans (ConcreteCategory.congr_hom h3 z)
  · intro w v
    let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
        (obsCross A R u I w v) ≫
      toPoint (sliceSupport A I (pointK x)) (y, 0)
        (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)
    exact lift_cycle (slicePair A R I y) _ (fx.f _ b) (DiagPoint.map_cycle _ _ fx b hb)

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
