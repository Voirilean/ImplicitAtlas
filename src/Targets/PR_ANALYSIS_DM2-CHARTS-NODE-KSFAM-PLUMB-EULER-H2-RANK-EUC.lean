import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Homology.SurfaceTop.LocalRank.Euclidean.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set
namespace ImplicitAtlas.Impl.Homology.SurfaceTop
theorem verify_PR_ANALYSIS_DM2_H2_RANK_EUC :
  VFC.cycleOver {0} rankReferenceChain ∧
    ∀ z : (VFC.CQ (VFC.Rn 2)).X 2, VFC.cycleOver {0} z →
      ∃! a : ℚ, VFC.sameOver {0} (a • rankReferenceChain) z :=
  euclidean_point_rank

end ImplicitAtlas.Impl.Homology.SurfaceTop
