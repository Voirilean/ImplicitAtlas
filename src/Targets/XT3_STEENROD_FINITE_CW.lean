import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- A.9 有限 CW 复形上 Steenrod 同调与奇异同调一致 -/
theorem verify_XT3_STEENROD_FINITE_CW :
    SteenrodFiniteCWStatement ℚ :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.proved
