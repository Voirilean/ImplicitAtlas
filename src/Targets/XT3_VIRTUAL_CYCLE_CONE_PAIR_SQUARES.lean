import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Basic
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_CONE_PAIR_SQUARES :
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
        S.v.app (Opposite.op L) (zerothMap ja L z))
    :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.proved
