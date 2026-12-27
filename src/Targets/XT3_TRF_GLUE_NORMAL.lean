import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local

theorem verify_XT3_TRF_GLUE_NORMAL :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] (C : LocalSimplexCover B n),
      ∃ C' : LocalSimplexCover B n,
        ∀ i : Fin C'.card, ∃ j : Fin C.card,
          (C'.simplices i).closedImage ⊆ (C.simplices j).openImage :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal.proved
