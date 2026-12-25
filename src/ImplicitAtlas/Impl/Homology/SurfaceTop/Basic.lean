import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.SurfaceTop.Components.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.Compact.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.Noncompact.Basic

/-!
# The top homology of a Riemann surface with finitely many components

The compact and non-compact connected cases, inserted in the decomposition over components.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

/-- `H₂(M;ℚ)` is finite dimensional, of dimension the number of compact components. -/
theorem surface_H2 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M] [Finite (ConnectedComponents M)],
      FiniteDimensional ℚ (VFC.HQ 2 M) ∧
      Module.finrank ℚ (VFC.HQ 2 M) =
        Nat.card {c : ConnectedComponents M //
          IsCompact ((fun x : M => (x : ConnectedComponents M)) ⁻¹' {c})} :=
  surface_H2_of_connected connected_compact_surface_H2 connected_noncompact_surface_H2

end ImplicitAtlas.Impl.Homology.SurfaceTop
