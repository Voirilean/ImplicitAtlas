import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_FLOW :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      FlowStatement M ∧ (∀ f : X → ℝ, IsMorse E f → (criticalLocus E f).Finite) ∧
      ∀ (J : CompatibleJ M) (f : X → ℝ), InvariantCylinderStatement J f :=
  ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved
