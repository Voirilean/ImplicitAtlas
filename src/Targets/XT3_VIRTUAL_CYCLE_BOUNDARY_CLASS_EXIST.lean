import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_BOUNDARY_CLASS_EXIST :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    GA.LocallyOrientable A →
    ∀ (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
      (w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R),
      IsVFCWith A R h O e v → IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (a : HA.compactCechH
          (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1))
        (a' : HA.compactCechH
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1)),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1) a'
          (fromVanishing A R Obd _ (d - 1) a) →
        ∃ b : HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1),
          CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) a' b ∧
          ∀ b' : HA.compactCechH (orientationComplex O A.boundary) d,
            HEq b b' → v b' = HA.shiftSign R (d - 1) * w a :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.proved
