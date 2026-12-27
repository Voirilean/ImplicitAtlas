import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 紧光滑嵌入子流形的管状邻域与光滑最近点投影 -/
theorem verify_XT3_COFINAL_TUBULAR_PROJ :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B]
      (n N : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (f : B → EuclideanSpace ℝ (Fin N)),
      ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f →
      Function.Injective f →
      (∀ x : B, Function.Injective
        (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)) →
      ∃ (ε : ℝ) (proj : EuclideanSpace ℝ (Fin N) → B),
        0 < ε ∧
        (∀ x : B, proj (f x) = x) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, VFC.Rn n) ∞ proj
          (Metric.thickening ε (Set.range f)) ∧
        (∀ y ∈ Metric.thickening ε (Set.range f), ∀ x : B,
          dist y (f (proj y)) ≤ dist y (f x)) ∧
        (∀ y ∈ Metric.thickening ε (Set.range f),
          ∀ v : TangentSpace 𝓘(ℝ, VFC.Rn n) (proj y),
            inner (𝕜 := ℝ) (y - f (proj y))
              (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f (proj y) v) = 0) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
