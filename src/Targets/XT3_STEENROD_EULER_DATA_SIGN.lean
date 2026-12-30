import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- Prop. 5.3.4 虚基本类等于带号的紧支 Euler 类 -/
theorem verify_XT3_STEENROD_EULER_DATA_SIGN :
  VirtualEulerSignStatement :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.proved
