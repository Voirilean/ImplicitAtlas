import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_BOUNDARY_PUSH :
  ∀ (R : Type) [CommRing R], PushCorrespondenceStatement (R := R) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.proved
