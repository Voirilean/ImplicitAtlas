import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Refine.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SMOOTH_EULER_THOM_SHEAF_REFINE :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [MetrizableSpace X]
      (P : HA.OpenModule R X), Subsingleton (P.obj ⊥) →
      (∀ (U : Opens X) (s : P.obj U) (x : X), x ∈ U →
        ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ (P.res U V h).hom s = 0) →
      ∀ (A : Opens X) (p : ℕ) (V : PairCover X A) (c : HA.CechCochains P V.cover p),
        ∃ (W : PairCover X A) (m : PairCoverMap (ContinuousMap.id X) V W),
          m.pull (idCoeff P) p c = 0 :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Refine.proved
