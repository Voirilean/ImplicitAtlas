import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Unit.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- (5.0.2) 在单点上的单位归一化 -/
theorem verify_XT3_STEENROD_NEIGHBORHOOD_SHADOW_UNIT :
    ∃ h : FinitePolyhedron Unit,
      (∃! z, Shadow.SteenrodUnit z) ∧ (∃! y, Shadow.SingularUnit y) ∧
      ∀ z, Shadow.SteenrodUnit z → Shadow.SingularUnit (polyhedralImage Unit h 0 z) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Unit.proved
