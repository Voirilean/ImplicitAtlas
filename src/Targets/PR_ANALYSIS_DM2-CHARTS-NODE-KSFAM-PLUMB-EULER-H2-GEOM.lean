import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.RelativeGeometry.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_PLUMB_EULER_H2_GEOM :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M],
    (∀ A : Set M, IsCompact A → VFC.orientationOver 2 A) ∧
    (ConnectedSpace M →
      ∀ z w : (VFC.CQ M).X 2, VFC.cycleOver Set.univ z → VFC.cycleOver Set.univ w →
        ∀ x : M, VFC.sameOver {x} z w → ∀ y : M, VFC.sameOver {y} z w) :=
  surface_relative_geometry

end ImplicitAtlas.Impl.Homology.SurfaceTop
