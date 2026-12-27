import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Windows.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 由比较定理与共尾性拼装开窗邻域影子 -/
theorem verify_XT3_STEENROD_NEIGHBORHOOD_SHADOW_WINDOWS :
    PolyhedralComparisonStatement →
    (∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B], PolyhedraCofinal B) →
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      ∀ S : Set B, IsCompact S → ∀ d : ℕ,
        (∀ z : SteenrodH ℚ ↥S d, WindowIndependence d S z ∧ WindowCompatibility d S z ∧
          ∃! v : VFC.LocalClass d S, IsWindowShadow d S z v) ∧
        ∀ (D : Type) [TopologicalSpace D] [T2Space D] [SecondCountableTopology D] [CompactSpace D]
          (m : ℕ) [ChartedSpace (VFC.Rn m) D] [IsManifold 𝓘(ℝ, VFC.Rn m) ∞ D],
          ∀ T : Set D, IsCompact T → WindowNaturality d S T :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Windows.proved
