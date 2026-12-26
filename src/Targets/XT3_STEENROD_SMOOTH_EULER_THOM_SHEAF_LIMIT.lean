import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_SMOOTH_EULER_THOM_SHEAF_LIMIT :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (F : HA.OpenModule R X)
      (A : Opens X) (p : ℕ),
      (∀ x : RelCechH F A p, ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p)
        (hc : c ∈ relCocycles F V p), relClass F A p V c hc = x) ∧
      (∀ (V W : PairCover X A) (m m' : PairCoverMap (ContinuousMap.id X) V W)
        (z : HA.CechCochains F V.cover p), z ∈ relCocycles F V p →
          m.pull (idCoeff F) p z - m'.pull (idCoeff F) p z ∈ relCoboundaries F W p) ∧
      (∀ (V : PairCover X A) (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p),
        relClass F A p V c hc = 0 ↔ ∃ (W : PairCover X A)
          (m : PairCoverMap (ContinuousMap.id X) V W), m.pull (idCoeff F) p c ∈ relCoboundaries F W p) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.proved
