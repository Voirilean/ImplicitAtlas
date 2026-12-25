import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.HA

theorem verify_XT3_HA_CONVENTION_NOBOUNDARY :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M],
      NoBoundaryRelief (R := R) (n := n) (M := M) :=
  ImplicitAtlas.Impl.Full.HA.ReliefConvention.noBoundaryRelief
