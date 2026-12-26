import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Basic

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

theorem verify_XT3_ABSOLUTE_RELATIVE_ZEROTH :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A → GA.IsOrientation A R O →
      (∃ loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (VA.partialRel A R I J))
          (VA.orientationComplex O (VA.outsideFoot A I J ∪ A.boundary)),
        (∀ I J (hIJ : I ⊆ J), VA.ZerothIso (loc I J hIJ)) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : VA.outsideFoot A I' J' ∪ A.boundary ⊆ VA.outsideFoot A I J ∪ A.boundary)
          (K : ImplicitAtlas.KSet X) (z : ((VA.partialRel A R I J).obj K).homology 0),
          VA.zerothMap (loc I' J' b) K
              (HomologicalComplex.homologyMap
                (VA.transitionWeight A.lab R h J J' • (VA.relTransfer A R I J a b c).app K) 0 z) =
            (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K)
              (VA.zerothMap (loc I J hIJ) K z))) ∧
      (∃ loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (VA.partialAbs A R I J))
          (VA.orientationComplex O (VA.outsideFoot A I J)),
        (∀ I J (hIJ : I ⊆ J), VA.ZerothIso (loc I J hIJ)) ∧
        (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : VA.outsideFoot A I' J' ⊆ VA.outsideFoot A I J)
          (K : ImplicitAtlas.KSet X) (z : ((VA.partialAbs A R I J).obj K).homology 0),
          VA.zerothMap (loc I' J' b) K
              (HomologicalComplex.homologyMap
                (VA.transitionWeight A.lab R h J J' • (VA.absTransfer A R I J a b c).app K) 0 z) =
            (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K)
              (VA.zerothMap (loc I J hIJ) K z))) :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientation.proved
