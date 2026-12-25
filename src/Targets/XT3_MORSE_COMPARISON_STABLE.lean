import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_STABLE :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ f : X → ℝ, IsMorse E f → (criticalLocus E f).Finite ∧
      ∀ (J : CompatibleJ M) (F : GradientFlow J f), TangentStatement F :=
  ImplicitAtlas.Impl.Full.MC.StableManifold.proved
