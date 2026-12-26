import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.3.1 核优先符号约定 -/
theorem verify_XT3_STEENROD_KERNEL_SIGN :
    KernelSignSummary :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign.proved
