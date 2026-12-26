import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic

open ImplicitAtlas.Full

theorem verify_XT3_VIRTUAL_CYCLE_COMPARE_SLICE :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      VA.SliceQuasiIsoStatement A R :=
  ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved
