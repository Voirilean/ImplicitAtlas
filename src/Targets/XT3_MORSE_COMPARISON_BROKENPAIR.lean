import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ (n : ℕ) (Λ : Type) (p q : X × Λ), BrokenPairStatement J f n Λ p q :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.proved
