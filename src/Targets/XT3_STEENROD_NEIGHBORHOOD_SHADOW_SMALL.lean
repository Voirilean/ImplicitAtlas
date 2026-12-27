import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 分割脉上的小链理论（任意拓扑空间、任意集合分割） -/
theorem verify_XT3_STEENROD_NEIGHBORHOOD_SHADOW_SMALL :
    ∀ (X : Type) [TopologicalSpace X] (P : Pieces X) (d : ℕ),
      (∀ y : VFC.HQ d X, ∃ a : (singularChainComplex ℚ X).cycles d,
          (singularChainComplex ℚ X).homologyπ d a = y ∧ Shadow.Small P d a) ∧
      (∀ a a' : (singularChainComplex ℚ X).cycles d, Shadow.Small P d a → Shadow.Small P d a' →
          (singularChainComplex ℚ X).homologyπ d a = (singularChainComplex ℚ X).homologyπ d a' →
          ∃ e : NerveGroup ℚ P (d+1),
            Shadow.nerveImage P d a - Shadow.nerveImage P d a' = nerveBoundary ℚ P d e) ∧
      (∀ a : (singularChainComplex ℚ X).cycles (d+1), Shadow.Small P (d+1) a →
          nerveBoundary ℚ P d (Shadow.nerveImage P (d+1) a) = 0) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.proved
