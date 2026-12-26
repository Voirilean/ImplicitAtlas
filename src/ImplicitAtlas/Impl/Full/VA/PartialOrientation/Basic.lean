import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Basic

/-!
# `H⁰` of the partial complexes as compact sections of the orientation sheaf

Pardon (4.3.1)–(4.3.2), with the transfer compatibility used in Proposition 4.3.3.
The relative identification is proved in `PartialOrientation.Rel` and the absolute one in
`PartialOrientation.Abs`; this module pairs the two statements over the same data.  No global
identification is asserted here.
-/

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2200000

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation

/-- The relative and absolute degree-zero identifications, each compatible with the weighted
transfers. -/
theorem proved :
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
              (VA.zerothMap (loc I J hIJ) K z))) := by
  intro X _ _ _ ι _ _ d A R _ h O hlo hO
  exact ⟨Rel.proved X ι d A R h O hlo hO, Abs.proved X ι d A R h O hlo hO⟩

end ImplicitAtlas.Impl.Full.VA.PartialOrientation
