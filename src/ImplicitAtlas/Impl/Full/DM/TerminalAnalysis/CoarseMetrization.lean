import Mathlib

/-! Pardon §9.1, Def. 9.1.1: a compact Hausdorff second countable coarse space is metrizable. -/

namespace ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

open TopologicalSpace

/-- A metric inducing the given topology on a compact Hausdorff second countable space
(Urysohn metrization). -/
theorem metricOfCompactCoarseTopology : ∀ (X : Type) (t : TopologicalSpace X),
    @CompactSpace X t → @T2Space X t → @SecondCountableTopology X t →
    ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = t := by
  intro X t _ _ _
  haveI : MetrizableSpace X := by infer_instance
  exact ⟨metrizableSpaceMetric X, rfl⟩

end ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
