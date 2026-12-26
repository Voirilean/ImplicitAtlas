import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- Def. 5.4.2 相对 Steenrod 虚拟类及其到原泛函的投影 -/
theorem verify_XT3_STEENROD_VIRTUAL_CLASS :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary],
      VirtualClassStatement A R h O ∧
        ∀ I : VirtualInput A R h O, ∀ W : VirtualResolution I, ProjectionStatement W :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.proved
