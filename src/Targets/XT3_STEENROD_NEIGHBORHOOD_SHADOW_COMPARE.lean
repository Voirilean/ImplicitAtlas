import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 有限多面体上 Steenrod 与奇异同调的 (5.0.1) 比较同构 -/
theorem verify_XT3_STEENROD_NEIGHBORHOOD_SHADOW_COMPARE :
    ∀ (X : Type) [TopologicalSpace X] (h : FinitePolyhedron X),
      CompactSpace X ∧ T2Space X ∧ ∀ d : ℕ,
        (∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y) ∧
        (∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z) ∧
        ∃ e : SteenrodH ℚ X d ≃ₗ[ℚ] VFC.HQ d X, ∀ z, e z = polyhedralImage X h d z :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.proved
