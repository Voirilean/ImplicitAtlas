import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.MorseFunctionExistence.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_GOODPAIR_MORSE :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∃ f : X → ℝ, IsMorse E f ∧ Set.InjOn f (criticalLocus E f) :=
  ImplicitAtlas.Impl.Full.MC.MorseFunctionExistence.proved
