import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
import ImplicitAtlas.Impl.Full.HF.FloerThickening.Residual
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Basic
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseMetrization

set_option synthInstance.maxHeartbeats 200000

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ScratchTrajectoriesSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit

/-- Uncurried marked-curve presentation and rigid auxiliary markings for every Floer cylinder tree
(Pardon Def. 10.2.2(i), Def. 9.1.1, Appendix B.1). -/
noncomputable def TreePresentationAll : Prop :=
  ∀ (k : ℕ) (T : AN.FloerCylinderTree k),
    Nonempty (FloerCurvePresentation T) ∧
    ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid

/-- Uncurried genus-0 Deligne–Mumford universal curve metrics, holomorphic charts, last-section and
rigid-curve comparisons, fibre continuity, permutation symmetry, and topological uniqueness of
`PointedClasses 0 (2 + r)` among all `CurveMetrics` admitting `atlasComparison` and
`ContinuousFibres` (Pardon §§9.1–9.2, B.1, C.1). -/
noncomputable def Genus0UniversalAll : Prop :=
  ∃ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)),
      (∀ x, GW.CurvePatchHolomorphic (A 0 (2 + r) h x)) ∧
      DM.atlasComparison C (A 0 (2 + r) h) ∧
      DM.lastSectionComparison C 0 (2 + r) ∧
      DM.rigidCurveComparison C 0 (2 + r)) ∧
    GW.ContinuousFibres C ∧
    (∀ (r s : ℕ) (σ : Equiv.Perm (Fin s)),
      letI := C.curves 0 (2 + r + s)
      Continuous (DM.reorderClass (g := 0) (n := 2 + r) σ)) ∧
    (∀ (C' : DM.CurveMetrics) (A' : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C' (A' 0 (2 + r) h)) →
      GW.ContinuousFibres C' →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C'.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)

/-- Uncurried Gromov neighborhood-basis presentation (`BallsPresentGromov`) and Hausdorff separation
(`T2Space`) for every `GraphMetric` with universal topology (Pardon Def. 10.2.3(iv), §§9.1, B.9, C.9). -/
noncomputable def GromovBasisAndT2All : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (D : GraphMetric (GraphSpace X n)),
    D.HasUniversalTopology →
    BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D ∧
    @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Uncurried Gromov compactness (`CompactSpace`) for every `GraphMetric` with universal topology
(Pardon Def. 10.2.3(iv), §§B.9, C.9, B.11, C.11). -/
noncomputable def GromovCompactnessAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (D : GraphMetric (GraphSpace X n)),
    D.HasUniversalTopology →
    @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

/-- Uncurried `HF08CompactTrajectoryGeometry` across all closed symplectic manifolds. -/
noncomputable def CompactTrajectoryAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    HF08CompactTrajectoryGeometry M

/-- Uncurried face maps and `π`-recapping action maps (Pardon Def. 10.2.3(iv)–(v)). -/
noncomputable def FaceAndActionAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    (∀ n m (e : AN.FloerSimplex.Face m n) τ (σ : AN.FloerHamiltonianSimplex M.symp n)
      h i j a b p q u v, FaceMapStatement e τ σ h i j a b p q u v) ∧
    (∀ n (σ : AN.FloerHamiltonianSimplex M.symp n) g a b p q u v,
      ActionStatement σ g a b p q u v)

/-- Uncurried concatenation product maps (Pardon Def. 10.2.3(iv)). -/
noncomputable def ProductMapAll : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
    ∀ n m l (e : AN.FloerSimplex.Face m n) (f : AN.FloerSimplex.Face l n)
      τ υ (σ : AN.FloerHamiltonianSimplex M.symp n) h g i j k a b c d p q u v w,
      ProductMapStatement e f τ υ σ h g i j k a b c d p q u v w

/-- Compactness of the ordered simplex `AN.FloerSimplex n`. -/
private theorem compactSpace_floerSimplex (n : ℕ) : CompactSpace (AN.FloerSimplex n) := by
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
private theorem compactSpace_graphSpace {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ) :
    CompactSpace (GraphSpace X n) := by
  let eA : AN.AngleCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  have hCA : CompactSpace AN.AngleCircle := eA.symm.compactSpace
  have hCS : CompactSpace (AN.FloerSimplex n) := compactSpace_floerSimplex n
  exact @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex n) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex n) _ _ hCA hCS)

/-- Existence of a compatible metric on `GraphSpace X n`. -/
private theorem exists_compatible_metric_graphSpace {E X : Type} [NormedAddCommGroup E]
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
  let eA : AN.AngleCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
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
private theorem gromovTopology_eq_of_points_top_eq {E X : Type} [NormedAddCommGroup E]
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

theorem test_reduction
    (hTree : TreePresentationAll)
    (hDM : Genus0UniversalAll)
    (hBasisT2 : ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
      TreePresentationAll → Genus0UniversalAll → GromovBasisAndT2All)
    (hComp : ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
      TreePresentationAll → Genus0UniversalAll → GromovBasisAndT2All → GromovCompactnessAll)
    (hFA : ContinuationAll → CappedGeometryAll → TreePresentationAll → Genus0UniversalAll →
      CompactTrajectoryAll → FaceAndActionAll)
    (hProd : ContinuationAll → CappedGeometryAll → TreePresentationAll →
      Genus0UniversalAll → CompactTrajectoryAll → ProductMapAll) :
    TrajectoriesStep := by
  intro hCont hCap hNeck
  have hBT := hBasisT2 hCont hCap hNeck hTree hDM
  have hCP := hComp hCont hCap hNeck hTree hDM hBT
  have ⟨C, A, hA, hFib, _, hUniq⟩ := hDM
  have hCT : CompactTrajectoryAll := by
    intro E _ _ _ X _ _ M n σ γm γp
    obtain ⟨d, hd⟩ := exists_compatible_metric_graphSpace M n
    let D : GraphMetric (GraphSpace X n) := ⟨d, hd, C⟩
    have hD : D.HasUniversalTopology := ⟨A, fun r h => (hA r h).2.1, hFib⟩
    have hBT_D := hBT E X M n σ γm γp D hD
    have hCP_D := hCP E X M n σ γm γp D hD
    refine ⟨D, hBT_D.1, ?_, hCP_D, hBT_D.2⟩
    intro D' hB'
    obtain ⟨A', hA', hFib'⟩ := hB'.universal
    have hcompP : ∀ r : ℕ, 0 < r →
        @CompactSpace (DM.PointedClasses 0 (2 + r))
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hA r hsr).2.1.2.2.1
    have hpts : ∀ r : ℕ, 0 < r →
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D'.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hUniq D'.curves A' hA' hFib' r hsr).symm
    exact (gromovTopology_eq_of_points_top_eq M D D' hcompP hpts).symm
  have hFaceAct := hFA hCont hCap hTree hDM hCT
  have hProduct := hProd hCont hCap hTree hDM hCT
  intro E _ _ _ X _ _ M
  refine ⟨hCT E X M, ?_, ?_, (hFaceAct E X M).1, hProduct E X M, (hFaceAct E X M).2⟩
  · intro k T
    obtain ⟨⟨P⟩, _⟩ := hTree k T
    exact ⟨P.marked, P.curve, P.minus, P.plus⟩
  · intro n σ p q
    exact ⟨trajectoryIsoEquivalence σ p q, graphIsIsoInvariant σ p q,
      fun _ a => rawResidualMatchesAN a, fun _ a => residualMatchesAN a⟩

end ScratchTrajectoriesSplit
end
