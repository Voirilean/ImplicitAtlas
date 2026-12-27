import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Combinatorial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Basic

/-!
# Assembly: Compact smooth manifolds are finite polyhedra

This module assembles the three components of the triangulation pipeline:
1. `Local.proved` constructs a finite cover of `B` by affine chart simplices (`LocalSimplexCover B n`);
2. `Glue.proved` fits those chart simplices into a finite triangulation (`Nonempty (Tri B)`);
3. `Combinatorial.proved` converts `Nonempty (Tri B)` into `FinitePolyhedron B`.

The tubular closest-point projection hypotheses are retained verbatim in the signature to match
the locked target interface `XT3_TRF_BASIC` / `XT3_COFINAL_TRIANG_FROM_TUBE`.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- Every compact smooth manifold (with tubular closest-point projection hypotheses retained for
interface compatibility) admits a finite polyhedron structure `FinitePolyhedron B`. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B]
      (n N : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (f : B → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (proj : EuclideanSpace ℝ (Fin N) → B),
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f →
      Function.Injective f →
      (∀ x : B, Function.Injective
        (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)) →
      0 < ε →
      (∀ x : B, proj (f x) = x) →
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) ∞ proj
        (Metric.thickening ε (Set.range f)) →
      (∀ y ∈ Metric.thickening ε (Set.range f), ∀ x : B,
        dist y (f (proj y)) ≤ dist y (f x)) →
      (∀ y ∈ Metric.thickening ε (Set.range f),
        ∀ v : TangentSpace 𝓘(ℝ, VFC.Rn n) (proj y),
          inner (𝕜 := ℝ) (y - f (proj y))
            (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f (proj y) v) = 0) →
      FinitePolyhedron B := by
  intro B _ _ _ _ _ n _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨cov⟩ := Local.proved B n
  have htri := Glue.proved B n cov
  exact (Combinatorial.proved B).mpr htri

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube
