import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant.Basic

open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

theorem verify_XT3_TRF_FIT_SECANT :
    ∀ (n N : ℕ) (v : Fin (n + 1) → VFC.Rn n),
      AffineIndependent ℝ v →
      ∀ (F : VFC.Rn n → VFC.Rn N),
        (∀ x ∈ closedAffineSimplex v, ContDiffAt ℝ ∞ F x) →
        (∀ x ∈ closedAffineSimplex v, Function.Injective (fderiv ℝ F x)) →
        Function.Injective F →
        ∀ ε : ℝ, 0 < ε →
        ∃ (T : Tri ↥(closedAffineSimplex v)) (c : T.V → VFC.Rn N),
          (∀ x : ↥(closedAffineSimplex v),
            dist (∑ i, lam T x i • c i) (F x.1) ≤ ε) ∧
          Function.Injective (fun x : ↥(closedAffineSimplex v) =>
            ∑ i, lam T x i • c i) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant.proved
