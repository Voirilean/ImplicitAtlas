import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

theorem verify_XT3_ABSOLUTE_RELATIVE_PURITY :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      VA.PartialPurityStatement A R :=
  ImplicitAtlas.Impl.Full.VA.PartialPurity.proved
