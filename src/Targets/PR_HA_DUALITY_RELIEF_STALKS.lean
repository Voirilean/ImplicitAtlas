import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem verify_pr_ha_duality_relief_stalks : ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M),
    IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefStalks (R := R) (n := n) (M := M) (X := X) (N := N) :=
  relief_stalks_proved

end ImplicitAtlas.Full.XP
