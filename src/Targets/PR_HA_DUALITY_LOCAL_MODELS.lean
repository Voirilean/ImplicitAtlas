import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem verify_pr_ha_duality_local_models : ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n],
    (∀ x : EuclideanSpace ℝ (Fin n),
      Nonempty (pointH R x n ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n → Subsingleton ↥(pointH R x k)) ∧
    (∀ x : EuclideanHalfSpace n, (0 : ℝ) < x.1 0 →
      Nonempty (pointH R x n ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n → Subsingleton ↥(pointH R x k)) ∧
    (∀ x : EuclideanHalfSpace n, x.1 0 = 0 →
      Subsingleton ↥(pointH R x n)) ∧
    (∀ y : ↥(boundaryPoints n (EuclideanHalfSpace n)),
      Nonempty (pointH R y (n - 1) ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n - 1 → Subsingleton ↥(pointH R y k)) :=
  local_models_proved

end ImplicitAtlas.Full.XP
