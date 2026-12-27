import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueSection

/-!
# Boundary slice representatives of a cone cycle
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

include he hlo hja φ in
/-- At a boundary regular point, slice representatives of `W` read the section of `W`. -/
theorem key_boundary (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I)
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
    (hres : (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx)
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
          (e I x y.val p (valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
            (coneSection A R h φ O ja W)) w) ⊗ₜ[R] v) := by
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
      valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
        (coneSection A R h φ O ja W) := by
    rw [valueAt_coneSection A R h φ O ja W x Wx hres, LinearEquiv.symm_apply_eq]
    exact (congrArg (boundaryValueAt A R Obd Ky x' (Set.mem_singleton x)) hsq).trans (hv2 _)
  refine hbdry.trans ?_
  congr 4
  exact congrArg (fun t => e I x y.val p t) hval

include he hlo hja φ in
/-- At a boundary regular point, `W` has a slice representative. -/
theorem exists_boundary (x : X) (I : Finset ι) (y : GA.BoundaryRegular A I)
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
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx ∧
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
  let res := HomologicalComplex.homologyMap
    ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
      (Set.subset_univ _)) 0 (((HA.cone ((virtualBoundaryArrow A R h).app
        ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W)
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

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
