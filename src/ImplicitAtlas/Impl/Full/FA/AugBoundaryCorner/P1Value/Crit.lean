import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.Pin

/-!
# A criterion for the value of a relative cycle at a point

The value of a relative cycle is read off from the pin value of its class in the cone.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugmentedCoherence

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)
  (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (hja : IsAbsoluteOrientationIdentification A R h O u e ja)

/-- The class in the cone at `x` of a relative cycle at `x`. -/
def relClass (x : X) (z : ((virtualRel A R h).obj (pointK x)).cycles 0) :
    (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0 :=
  (HomologicalComplex.homologyMap
      (HA.coneIncl ((virtualBoundaryArrow A R h).app (pointK x))) 0).hom
    ((((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z)

include hja in
theorem isRelValueAt_of_ptVal (x : X)
    (z : ((virtualRel A R h).obj (pointK x)).cycles 0)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (val : O.fiber x)
    (hval : ptVal A R h φ O ja x (relClass A R h x z) = val)
    (hint : ∀ (I : Finset ι) (y : A.Regular I)
      (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I) w c,
      int I y p hy w c →
        (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (e I x y p val w) = c) :
    CornerValue.IsRelValueAt A R h u x z int := by
  intro I y p hy hN b zx hzx hom w l hl v ζ hζ
  let f := (virtualBoundaryArrow A R h).app (pointK x)
  let Wx := (HomologicalComplex.cyclesMap (HA.coneIncl f) 0).hom zx
  have hW : ((HA.cone f).iCycles 0).hom Wx =
      ((HA.coneIncl f).f 0).hom ((((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (HA.coneIncl f) 0) zx
  have hW2 : (((HA.cone f).iCycles 0).hom Wx).2 =
      ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
        (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I (pointK x)).f _).hom b)) := by
    rw [hW, HA.coneIncl_apply]
    exact hzx
  have hcl : ((HA.cone f).homologyπ 0).hom Wx = relClass A R h x z := by
    have n := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (HA.coneIncl f) 0) zx
    refine n.symm.trans ?_
    exact congrArg (fun t => (HomologicalComplex.homologyMap (HA.coneIncl f) 0).hom t) hom.symm
  have key := key_interior_loc A R h φ O u e ja hja x I y p hy hN b Wx hW2 w v ζ hζ
  rw [key, hcl, hval]
  rw [hint I y p hy w l hl]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value
