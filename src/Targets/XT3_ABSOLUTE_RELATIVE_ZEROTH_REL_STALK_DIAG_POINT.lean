import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.Basic

open CategoryTheory TopologicalSpace Opposite ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_STALK_DIAG_POINT :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (x : X), x ∉ VA.outsideFoot A I I ∪ A.boundary →
      ∃ θx : ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x,
          ∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
              (hy : y.val ∉ A.charts.bd I)
              (hN : (chainIndex (VA.chainShift A)).f
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
              (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
              (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
              (HomologicalComplex.homologyMap
                  (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                      (VA.obsCross A R u I w v) ≫
                    VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                      (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
                  (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
                HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
                  (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                  ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                    (e I x y p
                      ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                        (θx
                          (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                              (chainIndex (VA.chainShift A)) hN).inv.hom
                            ((HomologicalComplex.homologyMap
                              (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.proved
