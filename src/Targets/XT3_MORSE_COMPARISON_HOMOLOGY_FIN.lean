import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.Proof

open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem verify_XT3_MORSE_COMPARISON_HOMOLOGY_FIN :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f),
      IsMorseSmale F → ∀ (Λ : Type) (a b : X × Λ), a.1 ∈ criticalLocus E f → b.1 ∈ criticalLocus E f →
      morseIndex E f a.1 = morseIndex E f b.1 + 1 →
      CompactSpace (MorseSpace J f 0 Λ a b) ∧ DiscreteTopology (MorseSpace J f 0 Λ a b) :=
  ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.proved
