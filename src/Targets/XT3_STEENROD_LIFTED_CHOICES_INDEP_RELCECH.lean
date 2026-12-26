import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Basic

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_LIFTED_CHOICES_INDEP_RELCECH :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (O : GA.OrientationSystem X R)
      (p : DR.ClosedPair (VA.orientationSections O ∅)) [CompactSpace ↥p.Y]
      (hv : kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset p.Y)))) ≫ DR.closedRestriction p = 0),
      HA.isQuasiIso (toFiber (DR.closedRestriction p)
        (kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset p.Y))))) hv) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.proved
