import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_GOODPAIR :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      GoodPairStatement M :=
  ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity.proved
