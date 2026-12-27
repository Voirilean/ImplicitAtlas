import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.3.1 截面图册的典范定向 -/
theorem verify_XT3_STEENROD_CANONICAL_ORIENTATION :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι),
      CanonicalOrientationStatement R s A :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.proved
