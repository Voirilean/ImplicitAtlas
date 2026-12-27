import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Lipschitz.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

theorem verify_XT3_TRF_GLUE_LIPSCH :
    ∀ (n m : ℕ) (v : Fin (n + 1) → VFC.Rn n),
      AffineIndependent ℝ v →
      ∀ (F : VFC.Rn n → VFC.Rn m) (L : NNReal),
        LipschitzOnWith L F (closedAffineSimplex v) →
        ∀ ε : ℝ, 0 < ε →
        ∃ (T : Tri ↥(closedAffineSimplex v)) (c : T.V → VFC.Rn m),
          ∀ x : ↥(closedAffineSimplex v),
            dist (∑ i, lam T x i • c i) (F x.1) ≤ ε :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Lipschitz.proved
