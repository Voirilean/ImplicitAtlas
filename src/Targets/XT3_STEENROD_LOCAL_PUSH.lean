import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- A.9 局部系数推前：传输方图、提升存在、与提升无关、函子性 -/
theorem verify_XT3_STEENROD_LOCAL_PUSH :
    TransportSquareStatement ℚ ∧ LocalLiftExistenceStatement ℚ ∧
      LocalPushIndependentStatement ℚ ∧ LocalPushCompStatement ℚ :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush.proved
