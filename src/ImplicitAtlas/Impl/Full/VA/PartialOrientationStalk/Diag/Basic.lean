import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Basic

/-!
# The diagonal degree zero stalk isomorphism and its local description

Pardon Lemmas 4.3.1–4.3.2 (`I = J`).  Off the footprint and on the atlas boundary both sides are
zero (`DiagVanish`); at the other points the isomorphism and the local formula come from the
slice computation (`DiagPoint`); a family satisfying the local formula is given along compact
sets by sections of the vanishing sheaf (`DiagCont`).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ I : Finset ι,
      ∃ θ : ∀ x : X, ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x,
        (∀ (K : KSet X) (s : ((VA.partialRel A R I I).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : Opens X) (_ : x0 ∈ V)
            (a : (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ y ((HA.resH (VA.partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (HA.openGerm (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) V y hy).hom a) ∧
        (∀ (x : X),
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
                        (θ x
                          (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                              (chainIndex (VA.chainShift A)) hN).inv.hom
                            ((HomologicalComplex.homologyMap
                              (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo u e he I
  classical
  have key : ∀ x : X,
      ∃ θx : ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x,
        x ∉ VA.outsideFoot A I I ∪ A.boundary →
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
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v) := by
    intro x
    by_cases hx : x ∈ VA.outsideFoot A I I ∪ A.boundary
    · have hs := DiagVanish.proved X ι d A R hU O hlo I x hx
      have := hs.1
      have := hs.2
      exact ⟨LinearEquiv.ofLinear 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _)
        (LinearMap.ext fun _ => Subsingleton.elim _ _), fun h => absurd hx h⟩
    · obtain ⟨θx, hθ⟩ := DiagPoint.proved X ι d A R hU O hlo u e he I x hx
      exact ⟨θx, fun _ => hθ⟩
  choose θ hθ using key
  have h2 : ∀ (x : X),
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
                    (θ x
                      (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift A)) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v) := by
    intro x y p hy hN c w v
    by_cases hx : x ∈ VA.outsideFoot A I I ∪ A.boundary
    · have hz := DiagVanish.sliceChains_zero A R I hU x hx
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
      have hc : c = 0 := by
        have h0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) c
        simpa using h0
      subst hc
      simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
    · exact hθ x hx y p hy hN c w v
  exact ⟨θ, DiagCont.proved X ι d A R hU O hlo u e he I θ h2, h2⟩

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag
