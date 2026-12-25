import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.H2Open

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_H2OPEN :
∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [Finite (ConnectedComponents M)]
  [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (U : Set M), IsOpen U →
  Function.Injective (VFC.push 2 (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥U M)) ∧
    FiniteDimensional ℚ (VFC.HQ 2 ↥U) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.H2Open.h2_open_injective
