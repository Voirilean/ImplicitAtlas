import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 紧光滑流形的欧氏空间光滑单射浸入（初等 Whitney 嵌入） -/
theorem verify_XT3_COFINAL_WHITNEY_EMBED :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      ∃ (N : ℕ) (f : B → EuclideanSpace ℝ (Fin N)),
        ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
        Function.Injective f ∧
        ∀ x : B, Function.Injective
          (mfderiv 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.WhitneyEmbed.proved
