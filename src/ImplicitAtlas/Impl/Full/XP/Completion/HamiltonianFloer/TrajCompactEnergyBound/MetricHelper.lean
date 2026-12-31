import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Lightweight Metrizability Helper for Compact Manifolds

Constructs a compatible `MetricSpace X` and `SecondCountableTopology X` on a compact Hausdorff
manifold `X` modeled on a finite-dimensional real normed space `E`, isolated from heavy downstream
typeclass environments.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.MetricHelper

theorem exists_metric_of_compact_manifold
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [tX : TopologicalSpace X] [ChartedSpace E X]
    (hT2 : T2Space X) (hComp : CompactSpace X) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = tX ∧
      SecondCountableTopology X := by
  haveI : T2Space X := hT2
  haveI : CompactSpace X := hComp
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨m, hm⟩ := (TopologicalSpace.metrizableSpace_of_t3_secondCountable X).exists_metric
  exact ⟨m, hm, inferInstance⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.MetricHelper
