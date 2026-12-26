import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SMOOTH_EULER_THOM_LOCAL_CLASS :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] [MetrizableSpace B]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet),
    Function.Injective (chartPull R r (E := E) e U hU) ∧
    ∃ σ : OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U),
      ∀ (e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e'] (U' : Opens B) (hU' : (U' : Set B) ⊆ e'.baseSet)
        (h : U' ≤ U),
        chartPull R r (E := E) e' U' hU'
            (orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
              (show bundleOpen r (E := E) U' ≤ bundleOpen r (E := E) U from fun _ hx => h hx) σ) =
          chartTautological R r U' :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.proved
