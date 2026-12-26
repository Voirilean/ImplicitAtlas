import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Basic

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_LIFTED_CHOICES_INDEP_PUREAUG :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O),
      HA.isQuasiIso (kAug (VA.virtualRel A R h) ≫
        kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h))) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.proved
