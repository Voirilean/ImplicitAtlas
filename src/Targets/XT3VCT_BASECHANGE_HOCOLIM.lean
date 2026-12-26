import ImplicitAtlas.Specs.Full.VA.VirtualBaseChangeParts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory

theorem verify_XT3VCT_BASECHANGE_HOCOLIM :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (T : Type) [CommRing T] [Algebra R T]
    (p : PartialVirtualComparison A R T),
    ∃ b : VirtualComparison A R h T, b.toPartial = p :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.proved
