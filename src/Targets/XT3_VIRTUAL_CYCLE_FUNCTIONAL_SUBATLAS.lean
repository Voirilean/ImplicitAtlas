import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_FUNCTIONAL_SUBATLAS :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R),
      functionalExistence (A := A) (R := R) (h := h) (O := O) ∧
      SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
      RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) ∧
      EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.subatlasStatements
