import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_SMALLHAM :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ (J : CompatibleJ M) (H₀ : X → ℝ), SmallHamiltonianIdentification M J H₀ :=
  ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.proved
