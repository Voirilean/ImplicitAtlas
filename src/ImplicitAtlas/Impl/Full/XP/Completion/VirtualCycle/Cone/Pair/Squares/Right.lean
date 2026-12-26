import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Boundary

/-!
# The second square of (4.4.4) over every compact set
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

theorem right_square (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
    (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (φ : VirtualCone A R h)
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)))
    (hjb : IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb) (L : KSet X)
    (z : ((virtualAbs A R h).obj L).homology 0) :
    zerothMap jb L (HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 z) =
      (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op L) (zerothMap ja L z) := by
  refine sections_ext (boundarySections A R Obd) (boundarySections_sheaf A R Obd) L _ _
    fun y hy => ?_
  have hyL : (⟨{y}, isCompact_singleton⟩ : KSet X).1 ⊆ L.1 := Set.singleton_subset_iff.2 hy
  have hL : HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 ≫ zerothMap jb L ≫
        (boundarySections A R Obd).res L ⟨{y}, isCompact_singleton⟩ hyL =
      HomologicalComplex.homologyMap
          ((virtualAbs A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
        HomologicalComplex.homologyMap
          (virtualProjection A R h φ ⟨{y}, isCompact_singleton⟩) 0 ≫
        zerothMap jb ⟨{y}, isCompact_singleton⟩ := by
    have n2 : HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 ≫
          HomologicalComplex.homologyMap
            ((virtualBoundary A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 =
        HomologicalComplex.homologyMap
            ((virtualAbs A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
          HomologicalComplex.homologyMap
            (virtualProjection A R h φ ⟨{y}, isCompact_singleton⟩) 0 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        proj_naturality A R h φ L ⟨{y}, isCompact_singleton⟩ hyL]
    refine (congrArg (HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 ≫ ·)
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res jb L
        ⟨{y}, isCompact_singleton⟩ hyL).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ zerothMap jb ⟨{y}, isCompact_singleton⟩) n2).trans
      (Category.assoc _ _ _)
  have hR : zerothMap ja L ≫
        (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op L) ≫
        (boundarySections A R Obd).res L ⟨{y}, isCompact_singleton⟩ hyL =
      HomologicalComplex.homologyMap
          ((virtualAbs A R h).res L ⟨{y}, isCompact_singleton⟩ hyL) 0 ≫
        zerothMap ja ⟨{y}, isCompact_singleton⟩ ≫
        (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op ⟨{y}, isCompact_singleton⟩) := by
    have n4 : (orientationSections O ∅).res L ⟨{y}, isCompact_singleton⟩ hyL ≫
          (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op ⟨{y}, isCompact_singleton⟩) =
        (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op L) ≫
          (boundarySections A R Obd).res L ⟨{y}, isCompact_singleton⟩ hyL :=
      (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).naturality
        (homOfLE (show (⟨{y}, isCompact_singleton⟩ : KSet X) ≤ L from hyL)).op
    refine (congrArg (zerothMap ja L ≫ ·) n4.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ (HA.alphaToCompactMap (vanishingIncl O ∅ ≫
          GA.boundaryRestriction A hb O Obd e he eb heb)).app (op ⟨{y}, isCompact_singleton⟩))
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.zerothMap_res ja L
        ⟨{y}, isCompact_singleton⟩ hyL).symm).trans (Category.assoc _ _ _)
  exact chase_square hL hR (fun x => square_proj A R h O hb Obd e he eb heb hlo u ja hja φ jb hjb y x) z

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
