import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SMOOTH_EULER_THOM_LOCAL_VANISH :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet),
    ∀ (W : Opens (TotalSpace (VFC.Rn r) E)), W ≤ bundleOpen r (E := E) U → ∀ q < r,
      Subsingleton (OrientedH R r (E := E) (bundleProj r) (zeroComplement r) q W) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.proved
