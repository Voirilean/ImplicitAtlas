import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Basic

open CategoryTheory

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH_REL_STALK :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (O : ImplicitAtlas.Full.GA.OrientationSystem X R),
      ImplicitAtlas.Full.GA.LocallyOrientable A → ImplicitAtlas.Full.GA.IsOrientation A R O →
      ∃ θ : ∀ I J : Finset ι, I ⊆ J → ∀ x : X,
          ((ImplicitAtlas.Full.VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            ImplicitAtlas.Full.HA.openStalk (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)) x,
        (∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : ImplicitAtlas.KSet X)
            (s : ((ImplicitAtlas.Full.VA.partialRel A R I J).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : TopologicalSpace.Opens X) (_ : x0 ∈ V)
            (a : (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ I J hIJ y ((ImplicitAtlas.Full.HA.resH (ImplicitAtlas.Full.VA.partialRel A R I J) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (ImplicitAtlas.Full.HA.openGerm (ImplicitAtlas.Full.VA.vanishingOpen O (ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)) V y hy).hom a) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : ImplicitAtlas.Full.VA.outsideFoot A I' J' ∪ A.boundary ⊆
            ImplicitAtlas.Full.VA.outsideFoot A I J ∪ A.boundary)
          (x : X) (z : ((ImplicitAtlas.Full.VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0),
          θ I' J' b x
              ((HomologicalComplex.homologyMap
                (ImplicitAtlas.Full.VA.transitionWeight A.lab R h J J' •
                  (ImplicitAtlas.Full.VA.relTransfer A R I J a b c).app ⟨{x}, isCompact_singleton⟩) 0).hom z) =
            (ImplicitAtlas.Full.HA.aroundStalkMap (ImplicitAtlas.Full.VA.coeffInclusion O hsub) {x}).hom
              (θ I J hIJ x z)) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.proved
