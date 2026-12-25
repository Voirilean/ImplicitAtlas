import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.Global

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.HA

theorem verify_XT3_HA_CONVENTION_RELIEF_GLOBAL :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M) [T2Space ↥X] [LocallyCompactSpace ↥X],
      IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefGlobalComparison (R := R) (n := n) (M := M) (X := X) (N := N)
        (Hc := fun i => ModuleCat.of R
          (CompactCech.compactCechH (CompactCech.moduleKComplex (alphaToCompact (reliefSheaf R n X N))) i)) :=
  ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefGlobalComparison
