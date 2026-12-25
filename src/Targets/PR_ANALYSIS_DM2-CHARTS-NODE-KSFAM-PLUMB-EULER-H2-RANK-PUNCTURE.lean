import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Puncture.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_H2_RANK_PUNCTURE :
  ∃ c₀ : VFC.HQ 1 PuncturedPlane,
    c₀ ≠ 0 ∧ VFC.cycleOver {0} rankReferenceChain ∧
    PlaneBoundaryClass rankReferenceChain c₀ ∧
    (∀ c : VFC.HQ 1 PuncturedPlane, ∃! a : ℚ, c = a • c₀) :=
  puncture_triangle_basis

end ImplicitAtlas.Impl.Homology.SurfaceTop
