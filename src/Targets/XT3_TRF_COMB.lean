import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Combinatorial.Basic

open ImplicitAtlas.Full.SA

theorem verify_XT3_TRF_COMB :
    ∀ (X : Type) [TopologicalSpace X], FinitePolyhedron X ↔
      Nonempty (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Tri X) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Combinatorial.proved
