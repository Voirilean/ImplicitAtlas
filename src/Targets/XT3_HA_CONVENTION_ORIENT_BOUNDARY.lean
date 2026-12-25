import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.HA

theorem verify_XT3_HA_CONVENTION_ORIENT_BOUNDARY :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M],
      OrientationConeComparison (R := R) (n := n) (M := M) ∧
      BoundaryTargetComparison (R := R) (n := n) (M := M) ∧
      OrientationBoundarySequence (R := R) (n := n) (M := M) :=
  ImplicitAtlas.Impl.Full.HA.ReliefConvention.orientationBoundary
