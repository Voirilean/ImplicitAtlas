import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Chart.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_H2_RANK_CHART :
  (VFC.cycleOver {0} rankReferenceChain ∧
    ∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
      ∃! a : ℚ, VFC.sameOver {0} (a • rankReferenceChain) z) →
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
  surface_point_rank_from_plane

end ImplicitAtlas.Impl.Homology.SurfaceTop
