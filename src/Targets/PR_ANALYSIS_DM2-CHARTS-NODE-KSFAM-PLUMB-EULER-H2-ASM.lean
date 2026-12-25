import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_PLUMB_EULER_H2_ASM :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [Finite (ConnectedComponents M)],
    FiniteDimensional ℚ (VFC.HQ 2 M) ∧
    Module.finrank ℚ (VFC.HQ 2 M) =
      Nat.card {c : ConnectedComponents M //
        IsCompact ((fun x : M => (x : ConnectedComponents M)) ⁻¹' {c})} :=
  surface_H2

end ImplicitAtlas.Impl.Homology.SurfaceTop
