import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Interior

/-!
# The first square of (4.4.4) over every compact set
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem left_square (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hjr : IsRelativeOrientationIdentification A R h O u e jr)
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (φ : VirtualCone A R h) (L : KSet X) (z : ((virtualRel A R h).obj L).homology 0) :
    zerothMap ja L (HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 z) =
      (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app (op L)
        (zerothMap jr L z) := by
  refine sections_ext (orientationSections O ∅) (orientationSections_sheaf O ∅) L _ _
    fun y hy => ?_
  have hyL : (⟨{y}, isCompact_singleton⟩ : KSet X).1 ⊆ L.1 := Set.singleton_subset_iff.2 hy
  have hL : HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 ≫ zerothMap ja L ≫
        (orientationSections O ∅).res L ⟨{y}, isCompact_singleton⟩ hyL =
      HomologicalComplex.homologyMap
          ((virtualRel A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
        HomologicalComplex.homologyMap
          ((virtualIncl A R h).app ⟨{y}, isCompact_singleton⟩) 0 ≫
        zerothMap ja ⟨{y}, isCompact_singleton⟩ := by
    have n2 : HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 ≫
          HomologicalComplex.homologyMap
            ((virtualAbs A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 =
        HomologicalComplex.homologyMap
            ((virtualRel A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
          HomologicalComplex.homologyMap
            ((virtualIncl A R h).app ⟨{y}, isCompact_singleton⟩) 0 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        (virtualIncl A R h).naturality L ⟨{y}, isCompact_singleton⟩ hyL]
    refine (congrArg (HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 ≫ ·)
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res ja L
        ⟨{y}, isCompact_singleton⟩ hyL).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ zerothMap ja ⟨{y}, isCompact_singleton⟩) n2).trans
      (Category.assoc _ _ _)
  have hR : zerothMap jr L ≫
        (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app (op L) ≫
        (orientationSections O ∅).res L ⟨{y}, isCompact_singleton⟩ hyL =
      HomologicalComplex.homologyMap
          ((virtualRel A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
        zerothMap jr ⟨{y}, isCompact_singleton⟩ ≫
        (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app
          (op ⟨{y}, isCompact_singleton⟩) := by
    have n4 : (orientationSections O A.boundary).res L ⟨{y}, isCompact_singleton⟩ hyL ≫
          (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app
            (op ⟨{y}, isCompact_singleton⟩) =
        (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).app (op L) ≫
          (orientationSections O ∅).res L ⟨{y}, isCompact_singleton⟩ hyL :=
      (HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))).naturality
        (homOfLE (show (⟨{y}, isCompact_singleton⟩ : KSet X) ≤ L from hyL)).op
    refine (congrArg (zerothMap jr L ≫ ·) n4.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ (HA.alphaToCompactMap (coeffInclusion O
        (Set.empty_subset A.boundary))).app (op ⟨{y}, isCompact_singleton⟩))
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res jr L
        ⟨{y}, isCompact_singleton⟩ hyL).symm).trans (Category.assoc _ _ _)
  exact chase_square hL hR (fun x => square_incl A R h O hlo u e he jr ja hjr hja φ y x) z

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
