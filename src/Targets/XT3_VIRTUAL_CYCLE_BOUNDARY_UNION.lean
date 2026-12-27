import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_BOUNDARY_UNION :
  ∀ (R : Type) [CommRing R], DisjointUnionStatement (R := R) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.proved
