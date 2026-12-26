import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic

open CategoryTheory TopologicalSpace Opposite ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_STALK_SLICE :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      GA.UnitsAt A.lab R → GA.LocallyOrientable A →
      ∀ (I : Finset ι) (x : X),
        QuasiIso (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.proved
