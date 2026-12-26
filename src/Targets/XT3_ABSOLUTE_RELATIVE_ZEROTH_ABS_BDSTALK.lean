import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Basic

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_ABS_BDSTALK :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A → GA.IsOrientation A R O →
      (∀ (I J : Finset ι), I ⊆ J → ∀ x ∈ A.boundary, x ∈ A.regularImage I → x ∈ A.regularImage J →
        ∃ (K : KSet X) (hx : x ∈ interior K.1) (g : ((VA.partialAbs A R I J).obj K).homology 0),
          Function.Bijective fun r : R => r • (HA.resH (VA.partialAbs A R I J) 0 K
            ⟨{x}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 (interior_subset hx))).hom g) ∧
      (∀ (I J : Finset ι), I ⊆ J → ∀ x ∈ A.boundary, x ∉ A.regularImage I ∩ A.regularImage J →
        Subsingleton (((VA.partialAbs A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0)) ∧
      (∀ (I J : Finset ι) (hIJ : I ⊆ J), ∀ x ∈ A.boundary,
        x ∈ A.regularImage I → x ∈ A.regularImage J →
        Function.Bijective (HomologicalComplex.homologyMap
          ((VA.absTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
            ⟨{x}, isCompact_singleton⟩) 0)) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.proved
