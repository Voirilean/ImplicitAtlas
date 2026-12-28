import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueInterior
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.PointLemmas

/-!
# The value at an interior point determines the relative class (Pardon (4.3.1))
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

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
theorem exists_rel_rep (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (z : ((virtualRel A R h).obj (pointK x)).cycles 0) :
    ∃ (hN : (chainIndex (chainShift A)).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (b : (sliceChains A R I (pointK x)).X
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
      (zx : ((virtualRel A R h).obj (pointK x)).cycles 0),
      (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f _).hom b)) ∧
      (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z =
        (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom zx ∧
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
  let zv := HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 zc
  refine ⟨hN, b, zv, ?_, ?_, ?_⟩
  · exact (LongExact.iCycles_map _ 0 zc).trans
      (congrArg (fun t => ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom t) hzc1)
  · refine hzm.trans ?_
    refine Eq.trans ?_ (LongExact.map_π (HA.vertexIncl (relDiagram A R h (pointK x)) I) 0 zc)
    exact congrArg _ hmzc
  · intro w v
    let fx := evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
        (obsCross A R u I w v) ≫
      toPoint (sliceSupport A I (pointK x)) (y, 0)
        (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)
    exact lift_cycle (slicePair A R I y) _ (fx.f _ b) (DiagPoint.map_cycle _ _ fx b hb)

/-- The value at `x` of the section of a relative class of the point. -/
def pointValue (x : X) (z : ((virtualRel A R h).obj (pointK x)).cycles 0) : O.fiber x :=
  valueAt O ∅ (pointK x) x (Set.mem_singleton x)
    (zerothMap ja (pointK x) (absClass A R h φ (pointK x)
      (HomologicalComplex.homologyMap
        ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app (pointK x)) 0
        ((((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z))))

include hja in
/-- A slice representative reads the value of the class. -/
theorem value_eq_of_rep (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (hN : (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
    (b : (sliceChains A R I (pointK x)).X
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (zx : ((virtualRel A R h).obj (pointK x)).cycles 0)
    (hzx : (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx =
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
          (e I x y p (pointValue A R h φ O ja x zx) w) ⊗ₜ[R] v) := by
  have hx : x ∉ A.boundary := fun hx =>
    hy ((A.compatible.2.2.2.2.2.2 ∅ I y.val (A.base x) p).2 hx)
  have hKx : ∀ z ∈ (pointK x).1, z ∉ A.boundary := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hx
  let C := HA.cone ((virtualBoundaryArrow A R h).app (pointK x))
  let ι0 := (HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app (pointK x)
  let Wx := HomologicalComplex.cyclesMap ι0 0 zx
  let eb := ((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
    (((sliceChainMap A R I (pointK x)).f _).hom b)
  have hWx : (C.iCycles 0 Wx).2 =
      ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom eb := by
    have h1 : C.iCycles 0 Wx =
        ι0.f 0 ((((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx) :=
      LongExact.iCycles_map ι0 0 zx
    have h2 := h1.trans (HA.coneIncl_apply ((virtualBoundaryArrow A R h).app (pointK x)) 0 _)
    exact (congrArg Prod.snd h2).trans hzx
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
  have h6 : C.homologyπ 0 Wx = HomologicalComplex.homologyMap ι0 0
      ((((virtualRel A R h).obj (pointK x)).homologyπ 0).hom zx) :=
    (LongExact.map_π ι0 0 zx).symm
  refine habs.trans ?_
  unfold pointValue
  congr 4
  exact congrArg (fun t => e I x y p (valueAt O ∅ (pointK x) x (Set.mem_singleton x)
    (zerothMap ja (pointK x) t)))
    (h5.trans (congrArg (absClass A R h φ (pointK x)) h6))

include φ he hlo hja in
/-- Two relative classes of a point with the same prescribed value at one interior regular
point, on a generator of the obstruction line, are equal. -/
theorem rel_value_unique (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (z z' : ((virtualRel A R h).obj (pointK x)).cycles 0)
    (hz : IsRelValueAt A R h u x z int) (hz' : IsRelValueAt A R h u x z' int)
    (w : GA.ObsLine A.lab I R) (hw : Function.Surjective (fun r : R => r • w))
    (l : GA.interiorLine A I y R) (hl : int I y p hy w l) :
    (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z =
      (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z' := by
  have cancel : ∀ (M : Type) [AddCommGroup M] [Module R M] (a b : M),
      (∀ v : GA.ObsLine A.lab (Finset.univ \ I) R, a ⊗ₜ[R] v = b ⊗ₜ[R] v) → a = b := by
    intro M _ _ a b hab
    obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
    have h2 := congrArg (fun t => (TensorProduct.rid R M)
      (TensorProduct.map LinearMap.id fc.toLinearMap t)) (hab (fc.symm 1))
    simpa only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] using h2
  -- the value on the generator `w` is the prescribed one
  have key : ∀ z : ((virtualRel A R h).obj (pointK x)).cycles 0,
      IsRelValueAt A R h u x z int →
      (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
          (e I x y p (pointValue A R h φ O ja x z) w) = l := by
    intro z hz
    obtain ⟨hN, b, zx, h1, h2, h3⟩ :=
      exists_rel_rep A R h φ O u e ja he hlo hja x I y p hy z
    have hval : pointValue A R h φ O ja x z = pointValue A R h φ O ja x zx := by
      unfold pointValue
      rw [h2]
    rw [hval]
    refine cancel _ _ _ fun v => ?_
    obtain ⟨ζ, hζ⟩ := h3 w v
    have e1 := hz I y p hy hN b zx h1 h2 w l hl v ζ hζ
    have e2 := value_eq_of_rep A R h φ O u e ja hja x I y p hy hN b zx h1 w v ζ hζ
    exact (DiagPoint.cross_bij A R I u y hy).1 (e2.symm.trans e1)
  have hw' : e I x y p (pointValue A R h φ O ja x z) =
      e I x y p (pointValue A R h φ O ja x z') := by
    have h0 : e I x y p (pointValue A R h φ O ja x z) w =
        e I x y p (pointValue A R h φ O ja x z') w := by
      have hinj : Function.Injective (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom :=
        (ConcreteCategory.bijective_of_isIso
          (eqToHom (GA.chartLine_of_not_bd A I y hy R))).1
      exact hinj ((key z hz).trans (key z' hz').symm)
    refine DFunLike.ext _ _ fun v => ?_
    obtain ⟨r, rfl⟩ := hw v
    change e I x y p (pointValue A R h φ O ja x z) (r • w) =
      e I x y p (pointValue A R h φ O ja x z') (r • w)
    rw [map_smul, map_smul, h0]
  have hσ := (e I x y p).injective hw'
  have h1 := Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.PointLemmas.valueAt_point_injective
    O ∅ x isCompact_singleton hσ
  have h2 := (hja.1 (pointK x)).1 h1
  have h3 := congrArg (HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0) h2
  rw [absClass_inv, absClass_inv] at h3
  have hincl := congrArg (fun f => HomologicalComplex.homologyMap f 0) (φ.incl (pointK x))
  simp only [HomologicalComplex.homologyMap_comp] at hincl
  have hx : x ∉ A.boundary := fun hx =>
    hy ((A.compatible.2.2.2.2.2.2 ∅ I y.val (A.base x) p).2 hx)
  have hKx : ∀ z ∈ (pointK x).1, z ∉ A.boundary := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hx
  apply (Pair.Squares.incl_bijective A R h φ (pointK x) hKx).1
  have h4 : ∀ a : ((virtualRel A R h).obj (pointK x)).homology 0,
      HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0
          (HomologicalComplex.homologyMap ((virtualIncl A R h).app (pointK x)) 0 a) =
        HomologicalComplex.homologyMap
          ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app (pointK x)) 0 a :=
    fun a => ConcreteCategory.congr_hom hincl a
  have h5 := (h4 _).trans (h3.trans (h4 _).symm)
  have hφ : Function.Injective
      (HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0) := by
    intro a b hab
    have := congrArg (HomologicalComplex.homologyMap (φ.iso (pointK x)).inv 0) hab
    have hid := congrArg (fun f => HomologicalComplex.homologyMap f 0) (φ.iso (pointK x)).hom_inv_id
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hid
    exact (ConcreteCategory.congr_hom hid a).symm.trans (this.trans (ConcreteCategory.congr_hom hid b))
  exact hφ h5

end Generic

section Main

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

theorem relValueUnique : RelValueUniqueStatement := by
  intro c t s u0 x hlevel sx z z' hz
  obtain ⟨hloC, O', e', he', Φ, θ, -, -, -, hgen, -⟩ :=
    augConeScalar c.data s (c.Atl.atlas t s).atlas (c.ω.O t s) (c.ω.isOrientation t s)
      (c.ω.orientationCompatible t s) (c.ω.locallyOrientable t s) (Resolution.incIdx c.e t s)
      (c.hc t s) (c.restriction t s)
  have hx : x ∉ (closedA c.data t (le_refl s)).boundary := by
    intro hx
    have h1 : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
        ⟨s, le_refl s⟩ := hx
    rw [(c.subB.atlas t s).agree.2.1 x.val, hlevel] at h1
    exact lt_irrefl _ h1
  obtain ⟨I, y, hyreg, p⟩ := (closedA c.data t (le_refl s)).covering x
  have hy : y ∉ (closedA c.data t (le_refl s)).charts.bd I := fun hy =>
    hx (((closedA c.data t (le_refl s)).compatible.2.2.2.2.2.2 ∅ I y
      ((closedA c.data t (le_refl s)).base x) p).1 hy)
  obtain ⟨w, hwb, hex⟩ := hgen x I ⟨y, hyreg⟩ p hy
  obtain ⟨l, hl⟩ := hex sx
  obtain ⟨-, hexa⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
    (closedA c.data t (le_refl s)) c.R (c.data.units t s) O' hloC u0 e' he'
  obtain ⟨ja, hja, -⟩ := hexa
  have φ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data
    (closedA c.data t (le_refl s)) c.R (c.data.units t s)
  exact rel_value_unique (closedA c.data t (le_refl s)) c.R (c.data.units t s) φ O' u0 e' ja he'
    hloC hja x I ⟨y, hyreg⟩ p hy _ z z' (hz z (Set.mem_insert _ _))
    (hz z' (Set.mem_insert_of_mem _ rfl)) w hwb.2 l hl

end Main

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

end
