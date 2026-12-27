import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SMOOTH_EULER_THOM_LOCAL :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B],
    ThomLocalStatement R r B E :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.proved
