import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseMetrization

open TopologicalSpace

theorem verify_PRC02B : ∀ (X : Type) (t : TopologicalSpace X),
    @CompactSpace X t → @T2Space X t → @SecondCountableTopology X t →
    ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = t :=
  ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.metricOfCompactCoarseTopology
