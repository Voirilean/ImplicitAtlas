import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.SurfaceTop.Basic

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_H2 :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [Finite (ConnectedComponents M)],
    FiniteDimensional ℚ (VFC.HQ 2 M) ∧
    Module.finrank ℚ (VFC.HQ 2 M) =
      Nat.card {c : ConnectedComponents M //
        IsCompact ((fun x : M => (x : ConnectedComponents M)) ⁻¹' {c})} :=
  ImplicitAtlas.Impl.Homology.SurfaceTop.surface_H2
