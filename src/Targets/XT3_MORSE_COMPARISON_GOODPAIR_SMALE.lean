import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_GOODPAIR_SMALE :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (J₀ : CompatibleJ M) (f₀ : X → ℝ), IsMorse E f₀ → Set.InjOn f₀ (criticalLocus E f₀) →
      GoodPairStatement M :=
  ImplicitAtlas.Impl.Full.MC.SmaleTransversality.proved
