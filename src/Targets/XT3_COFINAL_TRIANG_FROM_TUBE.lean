import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 由欧氏嵌入与管状最近点投影导出 FinitePolyhedron B（Cairns-Whitehead 核心步） -/
theorem verify_XT3_COFINAL_TRIANG_FROM_TUBE :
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
      FinitePolyhedron B :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.proved
