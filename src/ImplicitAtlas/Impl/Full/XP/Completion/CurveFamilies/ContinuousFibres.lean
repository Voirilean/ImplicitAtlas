import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FibreMetric
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SumMetric
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Raw
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Metrics

/-! A choice of metrics for the fibrewise continuity condition without a
global compactness assumption. This choice is only a fallback for indices
where no coarse topology is required. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem point_metric (g n : ℕ) :
    ∃ d : MetricSpace (PointedClasses g n), letI := d
      ∀ B : StableMarked g n, Continuous (intoUniversal B) := by
  choose d hd using fun x : StableClasses g n => Fibre.by_class x
  letI := d
  let e := (Equiv.sigmaFiberEquiv (Fibre.proj g n)).symm
  letI := SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)
  let m := MetricSpace.induced e e.injective inferInstance
  refine ⟨m,?_⟩
  intro B
  apply (continuous_induced_rng (f := e) (t₂ := (SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)).toUniformSpace.toTopologicalSpace)).mpr
  letI : TopologicalSpace (Fibre.Space (DMcoarsePoint _ B)) :=
    (d (DMcoarsePoint _ B)).toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Σ x : StableClasses g n, Fibre.Space x) :=
    (SumMetric.metric (fun x : StableClasses g n => Fibre.Space x)).toUniformSpace.toTopologicalSpace
  exact (SumMetric.continuous_inclusion (X := fun x : StableClasses g n => Fibre.Space x)
    (DMcoarsePoint _ B)).comp (hd _ B rfl)

theorem fibre_metrics : ∃ D : CurveMetrics, ContinuousFibres D := by
  choose p hp using point_metric
  choose d _ using fun g n => metric_choice (WT.dmTopology g n) False (fun h => h.elim)
  exact ⟨⟨d,p⟩,hp⟩

theorem raw_data :
    ∃ (D : CurveMetrics) (A : CurveCharts), ContinuousFibres D ∧
      ∀ g n (h : stableRange g n) x, CurvePatchHolomorphic (A g n h x) := by
  obtain ⟨D,hD⟩ := fibre_metrics
  obtain ⟨A,hA⟩ := holomorphic_charts
  exact ⟨D,A,hD,hA⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
