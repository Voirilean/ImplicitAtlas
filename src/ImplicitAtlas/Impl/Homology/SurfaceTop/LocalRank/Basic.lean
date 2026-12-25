import Mathlib
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Euclidean.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Chart.Basic

/-!
# Local rank one of a surface at the centre of any chart

Hatcher §3.3: the planar computation `H₂(ℝ², ℝ² ∖ 0; ℚ) = ℚ` together with excision.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

/-- The point-relative second homology of a surface has rank one at the centre of every chart. -/
theorem surface_point_rank :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M],
      ∀ (x : M) (φ : PartialHomeomorph (VFC.Rn 2) M),
        0 ∈ φ.source → φ 0 = x →
        (∀ z : (VFC.CQ M).X 2, VFC.cycleOver {x} z →
          ∃! a : ℚ, VFC.atPoint z x φ a) ∧
        (∀ (z w : (VFC.CQ M).X 2) (a : ℚ), VFC.atPoint z x φ a →
          (VFC.atPoint w x φ a ↔ VFC.sameOver {x} z w)) ∧
        (∀ (z : (VFC.CQ M).X 2) (a : ℚ), VFC.atPoint z x φ a → VFC.cycleOver {x} z) ∧
        (∀ z : (VFC.CQ M).X 2, VFC.atPoint z x φ 1 →
          ∀ w : (VFC.CQ M).X 2, VFC.cycleOver {x} w →
          ∃! a : ℚ, VFC.sameOver {x} (a • z) w) :=
  surface_point_rank_from_plane euclidean_point_rank

end ImplicitAtlas.Impl.Homology.SurfaceTop
