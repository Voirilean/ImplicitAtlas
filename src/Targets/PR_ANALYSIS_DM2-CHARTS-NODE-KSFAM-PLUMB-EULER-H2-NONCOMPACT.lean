import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.Noncompact.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_PLUMB_EULER_H2_NONCOMPACT :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
¬ IsCompact (Set.univ : Set M) → Subsingleton (VFC.HQ 2 M) :=
  connected_noncompact_surface_H2

end ImplicitAtlas.Impl.Homology.SurfaceTop
