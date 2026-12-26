import ImplicitAtlas.Specs.Full.VA.VirtualBaseChangeParts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory

theorem verify_XT3VCT_BASECHANGE_PARTIAL :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (T : Type) [CommRing T] [Algebra R T],
    Nonempty (PartialVirtualComparison A R T) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.proved
