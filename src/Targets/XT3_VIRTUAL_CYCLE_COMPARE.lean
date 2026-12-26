import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_COMPARE :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    pureComparison (A := A) (R := R) (h := h) ∧
    SliceQuasiIsoStatement (A := A) (R := R) ∧
    PartialPurityStatement (A := A) (R := R) ∧
    (∀ O : GA.OrientationSystem X R, PartialZerothStatement (A := A) (R := R) (O := O)) ∧
    OrientedComparisonStatement (A := A) (R := R) (h := h) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Compare.proved
