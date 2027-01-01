import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Basic
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseMetrization

set_option synthInstance.maxHeartbeats 200000

/-!
# Compactness, metrizability, and Heine–Cantor metric independence for `GraphSpace` / `gromovTopology`

Proves:
1. `compactSpace_floerSimplex` and `compactSpace_graphSpace` (compactness of `X × AngleCircle × Δⁿ`).
2. `exists_compatible_metric_graphSpace` (existence of a compatible metric on `GraphSpace X n`).
3. `gromovTopology_eq_of_points_top_eq` (Heine–Cantor metric independence: any two `GraphMetric`s on
   `GraphSpace X n` whose universal curve metrics induce the same topology on every compact
   `PointedClasses 0 (2 + r)` (`0 < r`) induce identical `gromovTopology`).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-- Compactness of the ordered simplex `AN.FloerSimplex n`. -/
theorem compactSpace_floerSimplex (n : ℕ) : CompactSpace (AN.FloerSimplex n) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact hx.2 i
  have hclosed : IsClosed (AN.floerSimplex n) := by
    have heq : AN.floerSimplex n =
        (⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2}, {x : Fin n → ℝ | x p.1.1 ≤ x p.1.2}) ∩
        (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} ∩ {x : Fin n → ℝ | x i ≤ 1}) := by
      ext x
      simp only [AN.floerSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Subtype.forall, Prod.forall, Monotone]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun p => ?_) (isClosed_iInter fun i => ?_)
    · exact isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Compactness of `GraphSpace X n` for a closed symplectic manifold `M`. -/
theorem compactSpace_graphSpace {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ) :
    CompactSpace (GraphSpace X n) := by
  let eA : AN.AngleCircle ≃ₜ Circle :=
    AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  have hCA : CompactSpace AN.AngleCircle := eA.symm.compactSpace
  have hCS : CompactSpace (AN.FloerSimplex n) := compactSpace_floerSimplex n
  exact @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex n) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex n) _ _ hCA hCS)

/-- Existence of a compatible metric on `GraphSpace X n`. -/
theorem exists_compatible_metric_graphSpace {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (n : ℕ) :
    ∃ d : MetricSpace (GraphSpace X n),
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (GraphSpace X n)) := by
  letI : CompactSpace X := M.compact
  letI : T2Space X := M.hausdorff
  have hSCX : SecondCountableTopology X :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.secondCountable_charted E X
  obtain ⟨dX, hdX⟩ := ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.metricOfCompactCoarseTopology
    X inferInstance M.compact M.hausdorff hSCX
  let eA : AN.AngleCircle ≃ₜ Circle :=
    AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  let dA : MetricSpace AN.AngleCircle := MetricSpace.induced eA eA.injective inferInstance
  have hdA : dA.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace AN.AngleCircle) :=
    eA.isInducing.eq_induced.symm
  let dS : MetricSpace (AN.FloerSimplex n) := inferInstance
  have hdS : dS.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (AN.FloerSimplex n)) := rfl
  let dAS : MetricSpace (AN.AngleCircle × AN.FloerSimplex n) := @Prod.metricSpaceMax _ _ dA dS
  let d : MetricSpace (GraphSpace X n) := @Prod.metricSpaceMax _ _ dX dAS
  refine ⟨d, ?_⟩
  change @instTopologicalSpaceProd X (AN.AngleCircle × AN.FloerSimplex n)
    dX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (@instTopologicalSpaceProd AN.AngleCircle (AN.FloerSimplex n)
      dA.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      dS.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) = _
  rw [hdX, hdA, hdS]

/-- Two metrics inducing the same compact topology are uniformly equivalent. -/
private theorem exists_metric_le_of_compact_eq_top {Y : Type*} (m₁ m₂ : MetricSpace Y)
    (htop : m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      m₂.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace Y m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : Y,
      @dist Y m₁.toDist p q < δ → @dist Y m₂.toDist p q < ε := by
  letI : MetricSpace Y := m₁
  have hcont : @Continuous Y Y m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m₂.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id := by
    rw [htop]
    exact @continuous_id Y m₂.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hunif : @UniformContinuous Y Y m₁.toPseudoMetricSpace.toUniformSpace
      m₂.toPseudoMetricSpace.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous Y Y
      m₁.toPseudoMetricSpace.toUniformSpace m₂.toPseudoMetricSpace.toUniformSpace
      hcomp id hcont
  exact (@Metric.uniformContinuous_iff Y Y m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace id).mp
    hunif ε hε

/-- On a compact product space, two metrics inducing the same topology yield cofinal
`metricGraphClose` relations. -/
private theorem metricGraphClose_of_compact_eq_top {Y : Type*} (m₁ m₂ : MetricSpace Y)
    (htop : m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      m₂.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace Y m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K L : Set Y, metricGraphClose m₁ K L δ → metricGraphClose m₂ K L ε := by
  obtain ⟨δ, hδ, hle⟩ := exists_metric_le_of_compact_eq_top m₁ m₂ htop hcomp ε hε
  refine ⟨δ, hδ, fun K L ⟨hKL, hLK⟩ => ⟨fun y hy => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨z, hz, hd⟩ := hKL y hy
    exact ⟨z, hz, hle y z hd⟩
  · obtain ⟨y, hy, hd⟩ := hLK z hz
    exact ⟨y, hy, hle z y hd⟩

/-- Metric independence of `gromovTopology`: any two `GraphMetric`s on `GraphSpace X n` whose
universal curve metrics induce the same topology on every compact `PointedClasses 0 (2 + r)`
(`0 < r`) induce identical `gromovTopology`. -/
theorem gromovTopology_eq_of_points_top_eq {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D₁ D₂ : GraphMetric (GraphSpace X n))
    (hcompP : ∀ r : ℕ, 0 < r →
      @CompactSpace (DM.PointedClasses 0 (2 + r))
        (D₁.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hpts : ∀ r : ℕ, 0 < r →
      (D₁.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (D₂.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :
    gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁ =
      gromovTopology (σ := σ) (γm := γm) (γp := γp) D₂ := by
  have hcompX : CompactSpace (GraphSpace X n) := compactSpace_graphSpace M n
  have htop_m : D₁.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      D₂.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    D₁.compatible.trans D₂.compatible.symm
  have hwg : ∀ {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r),
      a.wholeGraph D₁ L = a.wholeGraph D₂ L := by
    intro k r a L
    unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph
    rw [htop_m, hpts r L.positive]
  have hball : ∀ (D_a D_b : GraphMetric (GraphSpace X n))
      (htop_ab : D_a.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        D_b.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (hpts_ab : ∀ r : ℕ, 0 < r →
        (D_a.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D_b.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (hcomp_a : ∀ r : ℕ, 0 < r →
        @CompactSpace (DM.PointedClasses 0 (2 + r))
          (D_a.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      (hwg_ab : ∀ {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r),
        a.wholeGraph D_a L = a.wholeGraph D_b L)
      (a : StableTrajectory σ γm γp) {r : ℕ} (L : FloerAuxMarks a.1.2.tree r)
      (ε : ℝ) (hε : 0 < ε),
      ∃ δ : ℝ, 0 < δ ∧ floerBall D_a a L δ ⊆ floerBall D_b a L ε := by
    intro D_a D_b htop_ab hpts_ab hcomp_a hwg_ab a r L ε hε
    let m_a := FloerAuxMarks.productMetric D_a.metric D_a.curves r
    let m_b := FloerAuxMarks.productMetric D_b.metric D_b.curves r
    have hprod : m_a.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        m_b.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      rw [FloerAuxMarks.productMetric_topology, FloerAuxMarks.productMetric_topology,
        htop_ab, hpts_ab r L.positive]
    have hcomp_prod :
        @CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r))
          m_a.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      rw [FloerAuxMarks.productMetric_topology]
      have hcompX' : @CompactSpace (GraphSpace X n)
          D_a.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        rw [D_a.compatible]
        exact hcompX
      exact @instCompactSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
        D_a.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (D_a.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        hcompX' (hcomp_a r L.positive)
    obtain ⟨δ, hδ, hclose⟩ :=
      @metricGraphClose_of_compact_eq_top (GraphSpace X n × DM.PointedClasses 0 (2 + r))
        m_a m_b hprod hcomp_prod ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro x ⟨b, hb, K, hK⟩
    refine ⟨b, hb, K, ?_⟩
    rw [← hwg_ab b.1.2.toData K, ← hwg_ab a.1.2.toData L]
    exact hclose _ _ hK
  have hcompP₂ : ∀ r : ℕ, 0 < r →
      @CompactSpace (DM.PointedClasses 0 (2 + r))
        (D₂.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    intro r hr
    rw [← hpts r hr]
    exact hcompP r hr
  refine TopologicalSpace.ext_iff.mpr fun V => ?_
  rw [floerGromovOpen_iff, floerGromovOpen_iff]
  constructor
  · intro hV a ha r L hL
    obtain ⟨ε, hε, hsub⟩ := hV a ha r L hL
    obtain ⟨δ, hδ, hba⟩ := hball D₂ D₁ htop_m.symm (fun r hr => (hpts r hr).symm)
      hcompP₂ (fun a L => (hwg a L).symm) a L ε hε
    exact ⟨δ, hδ, hba.trans hsub⟩
  · intro hV a ha r L hL
    obtain ⟨ε, hε, hsub⟩ := hV a ha r L hL
    obtain ⟨δ, hδ, hba⟩ := hball D₁ D₂ htop_m hpts hcompP hwg a L ε hε
    exact ⟨δ, hδ, hba.trans hsub⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence
end
