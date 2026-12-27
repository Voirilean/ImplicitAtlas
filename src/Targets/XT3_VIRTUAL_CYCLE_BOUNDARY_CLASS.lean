import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Class.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_BOUNDARY_CLASS :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    BoundaryClassStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Class.proved
