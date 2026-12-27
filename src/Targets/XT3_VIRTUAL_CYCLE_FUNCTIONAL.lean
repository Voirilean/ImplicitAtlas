import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_FUNCTIONAL :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R),
    functionalExistence (A := A) (R := R) (h := h) (O := O) ∧
    SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
    ShrinkInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
    IdentificationChangeStatement (A := A) (R := R) (h := h) (O := O) ∧
    RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) ∧
    EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.proved
