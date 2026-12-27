import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.2 提升不变性：与选择无关、子图册、收缩图卡 -/
theorem verify_XT3_STEENROD_LIFTED_CHOICES :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), IndependenceStatement I ∧ LiftedSubatlasStatement A R h O ∧
      LiftedShrinkStatement A R h O :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.proved
