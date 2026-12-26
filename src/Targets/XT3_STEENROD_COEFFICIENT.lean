import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- 虚拟类的系数变换 -/
theorem verify_XT3_STEENROD_COEFFICIENT :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (R' : Type) [CommRing R'] [Algebra R R'], CoefficientChangeStatement A R h R' :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.proved
