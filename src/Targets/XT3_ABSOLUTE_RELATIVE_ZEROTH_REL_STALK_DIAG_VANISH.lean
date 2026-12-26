import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.Basic

open CategoryTheory TopologicalSpace Opposite ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_STALK_DIAG_VANISH :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (I : Finset ι) (x : X), x ∈ VA.outsideFoot A I I ∪ A.boundary →
        Subsingleton (((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0) ∧
          Subsingleton (HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.proved
