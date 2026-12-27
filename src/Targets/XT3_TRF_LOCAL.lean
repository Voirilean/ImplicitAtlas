import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic

open scoped Manifold ContDiff Topology TensorProduct

theorem verify_XT3_TRF_LOCAL :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      Nonempty (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.LocalSimplexCover B n) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.proved
