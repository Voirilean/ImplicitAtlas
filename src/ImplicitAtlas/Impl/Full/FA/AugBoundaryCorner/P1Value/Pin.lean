import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.Value

/-!
# Local versions of the pin lemmas

The value lemmas of `AugConePin` for an arbitrary class of the cone at a point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)

variable (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

/-- The value at `x` of a class of the cone at `x`. -/
def ptVal (x : X) (η : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0)) :
    O.fiber x :=
  valueAt O ∅ (pointK x) x (Set.mem_singleton x)
    (zerothMap ja (pointK x) (absClass A R h φ (pointK x) η))

include hja in
/-- At an interior regular point, slice representatives of `W` read the section of `W`. -/
theorem key_interior_loc (x : X) (I : Finset ι) (y : A.Regular I)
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
          (e I x y p (ptVal A R h φ O ja x
            (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx)) w) ⊗ₜ[R] v) := by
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
  unfold ptVal
  refine habs.trans ?_
  congr 4
  exact congrArg (fun t => e I x y p (valueAt O ∅ (pointK x) x (Set.mem_singleton x)
    (zerothMap ja (pointK x) t))) h5

include he hlo hja φ in
/-- At an interior regular point, `W` has a slice representative. -/
theorem exists_interior_loc (x : X)
    (η : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0)) (I : Finset ι) (y : A.Regular I)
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
      η = ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx ∧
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
  let res : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0) := η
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

include he hlo hja φ in
/-- At a boundary regular point, slice representatives of `W` read the section of `W`. -/
theorem key_boundary_loc (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
    (hM : (chainIndex (chainShift A)).f
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1)
    (a : (boundarySliceChains A R I (pointK x)).X
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
    (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0)
    (hWx : (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f _).hom a)))
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (ζ : (boundarySlicePair A R I y).cycles
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
    (hζ : ((boundarySlicePair A R I y).iCycles
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
              (obsCross A R u I w v) ≫
            toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
              (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a) :
    ((boundarySlicePair A R I y).homologyπ
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
      HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
          (e I x y.val p (ptVal A R h φ O ja x
            (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx)) w) ⊗ₜ[R] v) := by
  have hx : x ∈ A.boundary :=
    (A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) p).1 y.property
  have hb : GA.BoundaryRestrictionValid A := GA.boundaryRestrictionValid A
  obtain ⟨Obd, eb, heb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.existsOrientation_of_locallyOrientable
      ι ↥A.boundary (d - 1) (GA.boundaryAtlas A hb) R
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.dA_locallyOrientable A hlo)
  obtain ⟨jb, hjb⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.proved
      A R h O hb Obd e he eb heb hlo u
  let Ky := pointK x
  let C := HA.cone ((virtualBoundaryArrow A R h).app Ky)
  let π1 := (HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app Ky
  let zbd := HomologicalComplex.cyclesMap π1 0 Wx
  have hbdcyc : HEq ((((virtualBoundary A R h).obj Ky).iCycles 0).hom zbd)
      (((HA.vertexIncl (bdDiagram A R h Ky) I).f 1).hom
        (((boundaryChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hM).inv.hom
          (((boundarySliceChainMap A R I Ky).f _).hom a))) := by
    refine heq_of_eq ?_
    refine (LongExact.iCycles_map π1 0 Wx).trans ?_
    have h1 : C.iCycles 0 Wx =
        ((((HA.vertexIncl (bdDiagram A R h Ky) I).f (0 + 1)).hom
          (((boundaryChains A R I I Ky).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I Ky).f _).hom a)), (C.iCycles 0 Wx).2) :
          ((virtualBd A R h).obj Ky).X (0 + 1) × ((virtualRel A R h).obj Ky).X 0) :=
      Prod.ext hWx rfl
    refine (congrArg (π1.f 0) h1).trans ?_
    exact HA.coneProj_apply ((virtualBoundaryArrow A R h).app Ky) 0 _ _
  have hbdry := hjb.2 I Ky _ hM zbd a hbdcyc ⟨x, hx⟩ (Set.mem_singleton x) y p rfl w v ζ a
    HEq.rfl hζ
  have hproj : HomologicalComplex.homologyMap (virtualProjection A R h φ Ky) 0
        (absClass A R h φ Ky (C.homologyπ 0 Wx)) =
      (((virtualBoundary A R h).obj Ky).homologyπ 0) zbd := by
    have h1 : virtualProjection A R h φ Ky = (φ.iso Ky).hom ≫ π1 := rfl
    rw [h1, HomologicalComplex.homologyMap_comp]
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    rw [absClass_inv]
    exact LongExact.map_π π1 0 Wx
  have hsq := Pair.Squares.square_proj A R h O hb Obd e he eb heb hlo u ja hja φ jb hjb x
    (absClass A R h φ Ky (C.homologyπ 0 Wx))
  rw [hproj] at hsq
  let x' : ↥A.boundary := ⟨x, hx⟩
  have rb : (boundarySections A R Obd).res Ky Ky
      (Set.singleton_subset_iff.mpr (Set.mem_singleton x)) = 𝟙 _ :=
    (boundarySections A R Obd).res_id _
  have ro : (orientationSections O ∅).res Ky Ky
      (Set.singleton_subset_iff.mpr (Set.mem_singleton x)) = 𝟙 _ :=
    (orientationSections O ∅).res_id _
  have hv2 : ∀ t : (orientationSections O ∅).obj Ky,
      boundaryValueAt A R Obd Ky x' (Set.mem_singleton x)
          ((HA.alphaToCompactMap (vanishingIncl O ∅ ≫
              GA.boundaryRestriction A hb O Obd e he eb heb)).app (op Ky) t) =
        GA.boundaryFiber A hb O Obd e he eb heb x' (valueAt O ∅ Ky x (Set.mem_singleton x) t) := by
    intro t
    unfold boundaryValueAt
    have hv3 : valueAt O ∅ Ky x (Set.mem_singleton x) t =
        (HA.aroundStalkMap (vanishingIncl O ∅) {x}).hom t := by
      unfold valueAt
      rw [ro, Category.id_comp]
      try rfl
    rw [rb, hv3]
    change GA.boundaryDirectIso A Obd x'
      ((HA.aroundStalkMap (vanishingIncl O ∅ ≫
        GA.boundaryRestriction A hb O Obd e he eb heb) {x}).hom t) = _
    rw [HA.aroundStalkMap_comp]
    exact GA.boundaryRestriction_stalk A hb O Obd e he eb heb x' _
  have hval : (GA.boundaryFiber A hb O Obd e he eb heb x').symm
      (boundaryValueAt A R Obd Ky x' (Set.mem_singleton x) (zerothMap jb Ky
        ((((virtualBoundary A R h).obj Ky).homologyπ 0).hom zbd))) =
      ptVal A R h φ O ja x (C.homologyπ 0 Wx) := by
    unfold ptVal
    rw [LinearEquiv.symm_apply_eq]
    exact (congrArg (boundaryValueAt A R Obd Ky x' (Set.mem_singleton x)) hsq).trans (hv2 _)
  refine hbdry.trans ?_
  congr 4
  exact congrArg (fun t => e I x y.val p t) hval

include he hlo hja φ in
/-- At a boundary regular point, `W` has a slice representative. -/
theorem exists_boundary_loc (x : X)
    (η : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0)) (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) :
    ∃ (hM : (chainIndex (chainShift A)).f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1)
      (a : (boundarySliceChains A R I (pointK x)).X
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f _).hom a)) ∧
      η = ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx ∧
      ∀ (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
        ∃ ζ : (boundarySlicePair A R I y).cycles
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)),
          ((boundarySlicePair A R I y).iCycles
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
            ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
                (obsCross A R u I w v) ≫
              toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
                (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a := by
  have hx : x ∈ A.boundary :=
    (A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) p).1 y.property
  have hyI : x ∈ A.regularImage I := ⟨y.val.val, y.val.property, p⟩
  have hv := Pair.Squares.vertex_bijective A R h O hlo u e he ja hja I x hyI
  obtain ⟨hM, hM1⟩ := chainDeg_one A I y
  let res : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0) := η
  obtain ⟨w0, hw⟩ := hv.2 (absClass A R h φ (pointK x) res)
  obtain ⟨a, b, zP, ha, hzP, hπ⟩ :=
    Pair.Squares.representative A R h hlo I x hx _ hM hM1 w0
  let zv := HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP
  let Wx := HomologicalComplex.cyclesMap (φ.iso (pointK x)).hom 0 zv
  refine ⟨hM, a, Wx, ?_, ?_, ?_⟩
  · have h1 : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0) Wx =
        (φ.iso (pointK x)).hom.f 0 ((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0
          (((partialAbs A R I I).obj (pointK x)).iCycles 0 zP)) :=
      (LongExact.iCycles_map (φ.iso (pointK x)).hom 0 zv).trans
        (congrArg _ (LongExact.iCycles_map _ 0 zP))
    have h2 := h1.trans ((congrArg (fun t => (φ.iso (pointK x)).hom.f 0
      ((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0 t)) hzP).trans
        (φ.vertex I (pointK x) 0 _ _))
    exact congrArg Prod.fst h2
  · have h1 : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0 Wx =
        HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0
          (absClass A R h φ (pointK x) res) := by
      refine (LongExact.map_π (φ.iso (pointK x)).hom 0 zv).symm.trans (congrArg _ ?_)
      refine (LongExact.map_π (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP).symm.trans ?_
      exact (congrArg _ hπ).trans hw
    exact (h1.trans (absClass_inv A R h φ (pointK x) res)).symm
  · intro w v
    let fx := evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
        (obsCross A R u I w v) ≫
      toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
        (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)
    exact lift_cycle (boundarySlicePair A R I y) _ (fx.f _ a) (DiagPoint.map_cycle _ _ fx a ha)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

end
