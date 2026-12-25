import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.CFD

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_CFD :
∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M],
  SecondCountableTopology M ∧ Finite (ConnectedComponents M) ∧
    FiniteDimensional ℚ (VFC.HQ 0 M) ∧ FiniteDimensional ℚ (VFC.HQ 1 M) ∧
    FiniteDimensional ℚ (VFC.HQ 2 M) ∧
    Module.finrank ℚ (VFC.HQ 0 M) = Nat.card (ConnectedComponents M) ∧
    Module.finrank ℚ (VFC.HQ 2 M) = Nat.card (ConnectedComponents M) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.CFD.compact_surface_ranks
