import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- A.9 局部系数模型：底变换、常系数模型、闭子空间相对模型 -/
theorem verify_XT3_STEENROD_LOCAL_MODELS :
    (∀ (X : Type) [TopologicalSpace X], BaseChangeStatement ℚ X) ∧
      (∀ (X : Type) [TopologicalSpace X], ConstantModelStatement ℚ X) ∧ RestrictedModelStatement ℚ :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.proved
