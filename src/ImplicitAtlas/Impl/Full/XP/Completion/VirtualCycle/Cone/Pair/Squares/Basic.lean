import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Left
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Right

/-!
# Pardon, Proposition 4.4.2: the two squares (4.4.4) on `H⁰`

The relative and absolute identifications together with any boundary identification commute with
`o_{X rel ∂} → o_X → i_* o_{∂X}`.  Both squares are checked at points.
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

theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R)
      (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
      (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅)),
      IsRelativeOrientationIdentification A R h O u e jr →
      IsAbsoluteOrientationIdentification A R h O u e ja →
      ∀ (φ : VirtualCone A R h)
      (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd))),
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb →
      let S := orientationShortComplex A R O hb Obd e he eb heb
      (∀ (L : KSet X) (z : ((virtualRel A R h).obj L).homology 0),
        zerothMap ja L (HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 z) =
          S.u.app (Opposite.op L) (zerothMap jr L z)) ∧
      (∀ (L : KSet X) (z : ((virtualAbs A R h).obj L).homology 0),
        zerothMap jb L (HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 z) =
          S.v.app (Opposite.op L) (zerothMap ja L z)) := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo u jr ja hjr hja φ jb hjb S
  exact ⟨left_square A R h O hlo u e he jr ja hjr hja φ,
    right_square A R h O hb Obd e he eb heb hlo u ja hja φ jb hjb⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
