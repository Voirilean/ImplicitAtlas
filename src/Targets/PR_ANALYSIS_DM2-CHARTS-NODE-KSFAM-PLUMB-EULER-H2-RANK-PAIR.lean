import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Pair.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_H2_RANK_PAIR :
  (∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
      ∃! c : VFC.HQ 1 PuncturedPlane, PlaneBoundaryClass z c) ∧
  (∀ (z w : (VFC.CQ (VFC.Rn 2)).X 2) (c d : VFC.HQ 1 PuncturedPlane),
      VFC.cycleOver {0} z → VFC.cycleOver {0} w →
      PlaneBoundaryClass z c → PlaneBoundaryClass w d →
      (VFC.sameOver {0} z w ↔ c = d)) ∧
  (∀ (z : (VFC.CQ (VFC.Rn 2)).X 2) (c : VFC.HQ 1 PuncturedPlane),
      VFC.cycleOver {0} z → PlaneBoundaryClass z c →
      ∀ a : ℚ, VFC.cycleOver {0} (a • z) ∧ PlaneBoundaryClass (a • z) (a • c)) :=
  plane_relative_boundary

end ImplicitAtlas.Impl.Homology.SurfaceTop
