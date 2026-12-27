import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Simplex.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

theorem verify_XT3_TRF_GLUE_SIMPLEX :
    ∀ (B : Type) [TopologicalSpace B] (n : ℕ) [ChartedSpace (VFC.Rn n) B]
      (s : ChartSimplex B n),
      ∃ T : Tri ↥(s.closedImage),
        (Fintype.card T.V = n + 1) ∧
          ∀ x : ↥(s.closedImage),
            ((x : B) ∈ s.openImage ↔ supp (lam T x) = Finset.univ) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Simplex.proved
