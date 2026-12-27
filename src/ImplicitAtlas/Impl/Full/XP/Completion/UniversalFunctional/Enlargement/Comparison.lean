import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.VertexClass
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.PointLemmas
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points

/-!
# Enlargement preserves the orientation identification (Pardon, (5.1.2))

Both identifications are described by the local formula on diagonal slice classes.  A section of
the orientation coefficients is determined by its values at the points.  At a boundary point the
stalk vanishes.  At an interior point the class of the smaller atlas is a slice class, its image
under the enlargement is a slice class of the larger atlas satisfying the transported formula
(`SliceProduct`), and the two local formulas are compared after cancelling the point cross
product with a generator of the added obstruction orientation line.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

theorem enlargementComparison :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), EnlargementComparisonStatement A R h O := by
  intro X _ _ _ ι _ _ d A R _ h O hlo e he S _ g u u' j j' hj hj' K x z w t hk ht hz hw
  refine ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.sections_ext _
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.orientationSections_sheaf
      O A.boundary) K _ _ fun p hp => ?_
  let P : KSet X := ⟨{p}, isCompact_singleton⟩
  have hPK : P.1 ⊆ K.1 := Set.singleton_subset_iff.2 hp
  -- restriction of the two cycles to the point
  let x' := (HomologicalComplex.cyclesMap
    ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).res K P hPK) 0).hom x
  let w' := (HomologicalComplex.cyclesMap ((virtualRel A R h).res K P hPK) 0).hom w
  have rj := Enlargement.Comparison.PointLemmas.res_zerothMap_class
    (F := virtualRel A R h) (G := orientationSections O A.boundary) j K P hPK w
  have rj' := Enlargement.Comparison.PointLemmas.res_zerothMap_class
    (F := virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h))
    (G := orientationSections O A.boundary) j' K P hPK x
  refine rj.trans (Eq.trans ?_ rj'.symm)
  -- boundary points
  by_cases hb : p ∈ A.boundary
  · have := Enlargement.Comparison.PointLemmas.section_point_subsingleton
      O A.boundary p hb isCompact_singleton
    exact Subsingleton.elim _ _
  -- interior points
  obtain ⟨I, y, hyr, foot⟩ := (A.restrict S g).covering p
  let y' : (A.restrict S g).Regular I := ⟨y, hyr⟩
  have hy : y'.val ∉ (A.restrict S g).charts.bd I := fun hm =>
    hb ((GA.foot_bd_iff (A.restrict S g) foot).1 hm)
  have hyA : y'.val ∉ A.charts.bd (GA.upSet S I) := fun hm =>
    hb ((GA.foot_bd_iff A (restrict_foot A S g foot)).1 hm)
  have hN := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    (A.restrict S g) I y'
  have hN' := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    A (GA.upSet S I) ⟨y'.val, hyr⟩
  have hlo' := GA.UniversalIdent.locallyOrientable_restrict (A := A) g hlo
  have he' := GA.UniversalIdent.compatible_restrict (A := A) g O e he
  obtain ⟨c, hc⟩ := Enlargement.Comparison.VertexClass.proved X ↥S d (A.restrict S g) R
    (unitsAt_restrict A S g R h) O hlo' (restrictFrames A S g R O e) he' I p
    ⟨y, hyr, foot⟩ hN
    ((((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj P).homologyπ 0).hom x')
  beta_reduce at hc
  have hw' : (((virtualRel A R h).obj P).iCycles 0).hom w' =
      ((extendVirtualRel A R h S g (unitsAt_restrict A S g R h) P).f 0).hom
        (HA.tensorIn ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj P)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0 (by omega)
          ((((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj P).iCycles 0).hom x' ⊗ₜ[R]
            ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom
              z)) := by
    exact Enlargement.Comparison.PointLemmas.restrict_exterior_relation
      ((virtualRel A R h).res K P hPK)
      ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).res K P hPK)
      (extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K)
      (extendVirtualRel A R h S g (unitsAt_restrict A S g R h) P)
      (extendVirtualRel_res A R h S g (unitsAt_restrict A S g R h) K P hPK) x z w hw
  obtain ⟨c', hc', hform⟩ := Enlargement.Comparison.SliceProduct.proved X ι d A R h O hlo e he S g
    u u' I P p rfl y' foot hy hyA hN hN' c z t hk ht hz x' hc.symm w' hw'
  -- the two local formulas
  let s' := (valueAt O A.boundary P p rfl).hom
    ((zerothMap j' P).hom
      ((((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj P).homologyπ 0).hom x'))
  let s := (valueAt O A.boundary P p rfl).hom
    ((zerothMap j P).hom ((((virtualRel A R h).obj P).homologyπ 0).hom w'))
  have f' := hform (e (GA.upSet S I) p y' (restrict_foot A S g foot) s') (fun w₁ v₁ => by
    have q := hj'.2 I P p rfl y' foot hy hN c w₁ v₁
    rw [hc] at q
    exact q)
  have hs : s = s' := by
    apply (e (GA.upSet S I) p y' (restrict_foot A S g foot)).injective
    refine LinearMap.ext fun w₂ => ?_
    apply (eqToIso (GA.chartLine_of_not_bd A (GA.upSet S I) y' hyA R)).toLinearEquiv.injective
    refine Enlargement.Comparison.PointLemmas.cross_obs_cancel A R u.leibniz (GA.upSet S I) y' hyA _ _ fun v₂ => ?_
    have q := hj.2 (GA.upSet S I) P p rfl y' (restrict_foot A S g foot) hyA hN' c' w₂ v₂
    rw [← hc'] at q
    exact q.symm.trans (f' w₂ v₂)
  exact Enlargement.Comparison.PointLemmas.valueAt_point_injective
    O A.boundary p isCompact_singleton hs

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
end
