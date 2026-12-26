import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_LIFTED_CHOICES_INDEP :
    (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ}
      (A : GA.Atlas X ι d) (A' : GA.Atlas X ι' d)
      (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
      (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O) (hp : I'.pair = I.pair)
      (hsub : A.boundary ⊆ A'.boundary)
      (r : HA.KArrow (VA.virtualRel A' R h') (VA.virtualRel A R h))
      (m : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ),
      DR.Homotopic
          (VA.Offset.translateMap d (r.app (VA.fullSupport X)) ≫ VA.virtualPush A R h)
          (VA.virtualPush A' R h' ≫ m) →
      (∀ x, I.τ (HomologicalComplex.homologyMap m 0 x) = I'.τ x) →
      (∀ (K : KSet X) (z : ((VA.virtualRel A' R h').obj K).homology 0),
        VA.zerothMap I.j K (HomologicalComplex.homologyMap (r.app K) 0 z) =
          (HA.alphaToCompactMap (VA.coeffInclusion O hsub)).app (op K) (VA.zerothMap I'.j K z)) →
      ∀ (W : VirtualResolution I) (W' : VirtualResolution I'), SameClass W W' hp) ∧
    (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), IndependenceStatement I) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.proved
