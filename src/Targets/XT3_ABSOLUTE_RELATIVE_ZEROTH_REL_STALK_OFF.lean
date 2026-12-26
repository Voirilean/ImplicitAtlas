import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic

open CategoryTheory TopologicalSpace Opposite ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_STALK_OFF :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R), GA.LocallyOrientable A →
      ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X),
        (x ∈ A.regularImage I ∩ A.regularImage J →
          Function.Bijective (HomologicalComplex.homologyMap
            (VA.transitionWeight A.lab R h J I •
              (VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
                ⟨{x}, isCompact_singleton⟩) 0).hom) ∧
        (x ∉ A.regularImage I ∩ A.regularImage J ∨ x ∈ A.boundary →
          Subsingleton (((VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0)) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved
