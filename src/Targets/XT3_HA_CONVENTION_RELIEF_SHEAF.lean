import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.HA

theorem verify_XT3_HA_CONVENTION_RELIEF_SHEAF :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M), IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefSheafComparison R n X N :=
  ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefSheafComparison
