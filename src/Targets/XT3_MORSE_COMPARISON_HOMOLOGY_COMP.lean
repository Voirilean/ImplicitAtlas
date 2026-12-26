import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Computation

open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem verify_XT3_MORSE_COMPARISON_HOMOLOGY_COMP :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (P : Type) [Fintype P] (ind : P → ℤ),
      (∀ p, 0 ≤ ind p) → (∀ p, ind p ≤ (Module.finrank ℝ E : ℤ)) →
      ∀ (D : RigidTrajectoryData P ind) (hc : CancellationStatement D),
      (∀ n : ℕ, Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(Comparison.HZ X n))) →
      Comparison.Computation M D :=
  ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Computation.proved
