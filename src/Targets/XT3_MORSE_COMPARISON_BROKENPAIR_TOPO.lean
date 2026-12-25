import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_TOPO :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ), IsMorse E f →
      (∀ (n : ℕ) (Λ : Type) (p q : X × Λ),
        T2Space (MorseSpace J f n Λ p q) ∧ SecondCountableTopology (MorseSpace J f n Λ p q)) ∧
      ∀ (Λ : Type) (p q : X × Λ) (Z : Type) [TopologicalSpace Z] (g : Z → X), Continuous g →
        (∀ z, g z ∉ criticalLocus E f) → ∀ h : Z → MorseSpace J f 0 Λ p q,
        (∀ z, (h z).pieces = 1 ∧ (g z, AN.FloerSimplex.vertex 0) ∈ (h z).image) →
          Continuous h :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved
