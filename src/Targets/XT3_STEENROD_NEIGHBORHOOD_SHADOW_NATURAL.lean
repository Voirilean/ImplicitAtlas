import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Naturality.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- (5.0.2) 比较对连续映射自然 -/
theorem verify_XT3_STEENROD_NEIGHBORHOOD_SHADOW_NATURAL :
    (∀ (X : Type) [TopologicalSpace X] (h : FinitePolyhedron X),
      CompactSpace X ∧ T2Space X ∧ ∀ d : ℕ,
        (∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y) ∧
        (∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z) ∧
        ∃ e : SteenrodH ℚ X d ≃ₗ[ℚ] VFC.HQ d X, ∀ z, e z = polyhedralImage X h d z) →
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (h : FinitePolyhedron X) (k : FinitePolyhedron Y) (d : ℕ)
      (f : C(X,Y)) (z : SteenrodH ℚ X d),
        polyhedralImage Y k d (steenrodPushH ℚ f d z) =
          VFC.push d f (polyhedralImage X h d z) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Naturality.proved
