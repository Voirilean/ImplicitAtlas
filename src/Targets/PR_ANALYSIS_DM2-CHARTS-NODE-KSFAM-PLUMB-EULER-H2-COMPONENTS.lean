import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.Components.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_PLUMB_EULER_H2_COMPONENTS :
  (hcompact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
IsCompact (Set.univ : Set M) → FiniteDimensional ℚ (VFC.HQ 2 M) ∧ Module.finrank ℚ (VFC.HQ 2 M) = 1) →
  (hnoncompact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
¬ IsCompact (Set.univ : Set M) → Subsingleton (VFC.HQ 2 M)) →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [Finite (ConnectedComponents M)],
    FiniteDimensional ℚ (VFC.HQ 2 M) ∧
    Module.finrank ℚ (VFC.HQ 2 M) =
      Nat.card {c : ConnectedComponents M //
        IsCompact ((fun x : M => (x : ConnectedComponents M)) ⁻¹' {c})} :=
  surface_H2_of_connected

end ImplicitAtlas.Impl.Homology.SurfaceTop
