import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

set_option synthInstance.maxHeartbeats 200000

/-!
# Lindelöf countable subcover and sequential compactness for `gromovTopology`

Unconditionally reduces `@CompactSpace _ (gromovTopology D)` to the sequential cluster-point
property in `floerBall D b L ε` (with per-term representatives), mirroring
`GW/GromovCompactness/Basic.lean`:
1. Compactness of `GraphSpace X n` and `GraphSpace X n × DM.PointedClasses 0 (2 + r)` (`r > 0`)
   under `Genus0DMData C A` with `D.curves = C`.
2. Compactness and nonemptiness of every `wholeGraph`, and equivalence of `metricGraphClose` with
   `Metric.hausdorffDist < ε` via `GW.graphClose_iff`.
3. Separability of `TopologicalSpace.NonemptyCompacts` on the compact metric product space,
   yielding countable dense graph centres and a genuine countable subcover for every open cover
   in `gromovTopology D`.
4. Deduction of `@CompactSpace _ (gromovTopology D)` from sequential cluster points in
   `floerBall`, handling empty `FloerModuli` (e.g. `X = Empty`, `dim E = 0` at `n = 0`) directly.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.CountableSubcover

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit

/-- Separability of `NonemptyCompacts` on any compact metric space yields countable Hausdorff-dense
centres for any family of nonempty compact subsets. -/
private theorem exists_countable_dense_compacts {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {α : Type*} (f : α → TopologicalSpace.NonemptyCompacts Y) :
    ∃ S : Set α, S.Countable ∧ ∀ (a : α) (δ : ℝ), 0 < δ →
      ∃ c ∈ S, Metric.hausdorffDist (f c : Set Y) (f a : Set Y) < δ := by
  have hsep : TopologicalSpace.IsSeparable (Set.range f) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨c, hcsub, hc, hdense⟩ := hsep.exists_countable_dense_subset
  have hpre : ∀ y ∈ c, ∃ p, f p = y := fun y hy => hcsub hy
  choose pick hpick using hpre
  have : Countable c := hc.to_subtype
  refine ⟨Set.range fun y : c => pick y.1 y.2, Set.countable_range _, fun a δ hδ => ?_⟩
  have hmem : f a ∈ closure c := hdense (Set.mem_range_self _)
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  refine ⟨pick y hy, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  have hd : dist (f a) (f (pick y hy)) < δ := by rw [hpick]; exact hdist
  rw [dist_comm] at hd
  exact hd

section ModuliCompact

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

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

/-- Compactness of `GraphSpace X n = X × S¹ × Δⁿ` for any closed symplectic manifold `M`. -/
theorem compactSpace_graphSpace (M : GW.ClosedSymplectic E X) (n : ℕ) :
    CompactSpace (GraphSpace X n) := by
  let eA : AN.AngleCircle ≃ₜ Circle :=
    AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  have hCA : CompactSpace AN.AngleCircle := eA.symm.compactSpace
  have hCS : CompactSpace (AN.FloerSimplex n) := compactSpace_floerSimplex n
  exact @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex n) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex n) _ _ hCA hCS)

/-- Compactness of the product metric space `GraphSpace X n × DM.PointedClasses 0 (2 + r)` for
every `r > 0` under `Genus0DMData C A` and `D.curves = C`. -/
theorem compactSpace_product {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) (n : ℕ)
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C) {r : ℕ} (hr : 0 < r) :
    @CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r))
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  have hstab : DM.stableRange 0 (2 + r) := by
    unfold DM.stableRange
    omega
  have hP : @CompactSpace (DM.PointedClasses 0 (2 + r))
      (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [hD]
    exact (hData.atlas r hstab).2.2.1
  have hG : @CompactSpace (GraphSpace X n)
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [D.compatible]
    exact compactSpace_graphSpace M n
  have htop : (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    FloerAuxMarks.productMetric_topology D.metric D.curves r
  rw [htop]
  exact @instCompactSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
    D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hG hP

/-- Every `wholeGraph` is compact in the product metric space for `r > 0`. -/
theorem wholeGraph_compact {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    @IsCompact _
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (a.wholeGraph D L) := by
  have hcomp : @CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r))
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_product hData M n D hD L.positive
  have hcl : @IsClosed _
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (a.wholeGraph D L) := by
    rw [FloerAuxMarks.productMetric_topology D.metric D.curves r]
    exact @isClosed_closure (GraphSpace X n × DM.PointedClasses 0 (2 + r)) _
      (@instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
  exact @IsClosed.isCompact (GraphSpace X n × DM.PointedClasses 0 (2 + r))
    (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (a.wholeGraph D L) hcomp hcl

/-- Every `wholeGraph` is nonempty (witnessed by `(0, 0)` on the main cylinder of piece `0`). -/
theorem wholeGraph_nonempty {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n))
    {k r : ℕ} (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    (a.wholeGraph D L).Nonempty := by
  let i : Fin k := ⟨0, a.tree.one_le⟩
  let x := (a.tree.mainEquiv i).symm ((0 : AN.AngleCircle), (0 : ℝ))
  let q : a.tree.Preimage := (a.tree.main i, x.1)
  have hdom : q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf q.1) q.1 := by
    have hp : a.tree.pieceOf q.1 = i := a.tree.main_piece i
    rw [hp]
    change x.1 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i)
    simp only [AN.cylinderDomain, if_true, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact x.2
  refine ⟨((a.building.value q,
    (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2),
    L.point q), ?_⟩
  exact (@subset_closure (GraphSpace X n × DM.PointedClasses 0 (2 + r)) _
    (@instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    ⟨q, hdom, rfl⟩

/-- `metricGraphClose` on `wholeGraph`s is equivalent to `Metric.hausdorffDist < ε`. -/
theorem wholeGraph_close_iff {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k₁ k₂ r : ℕ}
    (a₁ : FloerTrajectoryData σ γm γp k₁) (L₁ : FloerAuxMarks a₁.tree r)
    (a₂ : FloerTrajectoryData σ γm γp k₂) (L₂ : FloerAuxMarks a₂.tree r) (ε : ℝ) :
    metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      (a₁.wholeGraph D L₁) (a₂.wholeGraph D L₂) ε ↔
    letI := FloerAuxMarks.productMetric D.metric D.curves r
    Metric.hausdorffDist (a₁.wholeGraph D L₁) (a₂.wholeGraph D L₂) < ε := by
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  exact GW.graphClose_iff
    (wholeGraph_compact hData M D hD a₁ L₁) (wholeGraph_compact hData M D hD a₂ L₂)
    (wholeGraph_nonempty D a₁ L₁) (wholeGraph_nonempty D a₂ L₂)

/-- Countable Hausdorff-dense centres among all `r`-marked graphs of stable trajectories. -/
theorem exists_countable_centres {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C) (r : ℕ) (hr : 0 < r) :
    ∃ S : Set (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r), S.Countable ∧
      ∀ (a : StableTrajectory σ γm γp) (L : FloerAuxMarks a.1.2.tree r) (δ : ℝ), 0 < δ →
        ∃ c ∈ S,
          letI := FloerAuxMarks.productMetric D.metric D.curves r
          Metric.hausdorffDist (c.1.1.2.toData.wholeGraph D c.2)
            (a.1.2.toData.wholeGraph D L) < δ := by
  letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
    FloerAuxMarks.productMetric D.metric D.curves r
  haveI : CompactSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
    compactSpace_product hData M n D hD hr
  let f : (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r) →
      @TopologicalSpace.NonemptyCompacts (GraphSpace X n × DM.PointedClasses 0 (2 + r))
        (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    fun p =>
      ⟨⟨p.1.1.2.toData.wholeGraph D p.2, wholeGraph_compact hData M D hD p.1.1.2.toData p.2⟩,
        wholeGraph_nonempty D p.1.1.2.toData p.2⟩
  obtain ⟨S, hS, hdense⟩ := @exists_countable_dense_compacts
    (GraphSpace X n × DM.PointedClasses 0 (2 + r))
    (FloerAuxMarks.productMetric D.metric D.curves r)
    (compactSpace_product hData M n D hD hr) _ f
  exact ⟨S, hS, fun a L δ hδ => hdense ⟨a, L⟩ δ hδ⟩

/-- Genuine Lindelöf countable-subcover theorem for `gromovTopology D`: every open cover of
`FloerModuli σ γm γp` admits a countable subcover. -/
theorem exists_countable_subcover {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    (hBalls : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    {ι : Type*} (U : ι → Set (FloerModuli σ γm γp))
    (hU : ∀ i, @IsOpen _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) (U i))
    (hcov : Set.univ ⊆ ⋃ i, U i) :
    ∃ I : Set ι, I.Countable ∧ Set.univ ⊆ ⋃ i ∈ I, U i := by
  have hcentres : ∀ r : ℕ,
      ∃ S : Set (Σ a : StableTrajectory σ γm γp, FloerAuxMarks a.1.2.tree r), S.Countable ∧
        (0 < r → ∀ (a : StableTrajectory σ γm γp) (L : FloerAuxMarks a.1.2.tree r) (δ : ℝ),
          0 < δ → ∃ c ∈ S,
            letI := FloerAuxMarks.productMetric D.metric D.curves r
            Metric.hausdorffDist (c.1.1.2.toData.wholeGraph D c.2)
              (a.1.2.toData.wholeGraph D L) < δ) := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨S, hS, h⟩ := exists_countable_centres hData M D hD r hr
      exact ⟨S, hS, fun _ => h⟩
    · exact ⟨∅, Set.countable_empty, fun h => absurd h hr⟩
  choose S hS hdense using hcentres
  have : ∀ r, Countable (S r) := fun r => (hS r).to_subtype
  let good : (Σ r : ℕ, S r × ℕ) → Prop := fun t =>
    ∃ i, floerBall D t.2.1.1.1 t.2.1.1.2 (1 / ((t.2.2 : ℝ) + 1)) ⊆ U i
  have : Countable {t // good t} := inferInstance
  choose pick hpick using fun t : {t // good t} => t.2
  refine ⟨Set.range pick, Set.countable_range _, fun x _ => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  obtain ⟨a, ha⟩ := Quot.exists_rep x
  obtain ⟨r, L, hL⟩ := hBalls.rigid a
  have hopen : FloerGromovOpen D (U i) := (floerGromovOpen_iff D (U i)).mp (hU i)
  obtain ⟨ε, hε, hVU⟩ := hopen a (ha.symm ▸ hi) r L hL
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨c, hc, hdist⟩ := hdense r L.positive a L (1 / ((m : ℝ) + 1)) hpos
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  have hfin : ∀ {k₁ k₂ : ℕ} (b₁ : FloerTrajectoryData σ γm γp k₁) (K₁ : FloerAuxMarks b₁.tree r)
      (b₂ : FloerTrajectoryData σ γm γp k₂) (K₂ : FloerAuxMarks b₂.tree r),
      EMetric.hausdorffEdist (b₁.wholeGraph D K₁) (b₂.wholeGraph D K₂) ≠ ⊤ := fun b₁ K₁ b₂ K₂ =>
    Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
      (wholeGraph_nonempty D b₁ K₁) (wholeGraph_nonempty D b₂ K₂)
      (wholeGraph_compact hData M D hD b₁ K₁).isBounded
      (wholeGraph_compact hData M D hD b₂ K₂).isBounded
  have hsub : floerBall D c.1 c.2 (1 / ((m : ℝ) + 1)) ⊆ floerBall D a L ε := by
    rintro y ⟨b, hb, K, hK⟩
    refine ⟨b, hb, K, (wholeGraph_close_iff hData M D hD b.1.2.toData K a.1.2.toData L ε).mpr ?_⟩
    have h1 := (wholeGraph_close_iff hData M D hD b.1.2.toData K c.1.1.2.toData c.2 _).mp hK
    have h2 := Metric.hausdorffDist_triangle
      (s := b.1.2.toData.wholeGraph D K)
      (t := c.1.1.2.toData.wholeGraph D c.2)
      (u := a.1.2.toData.wholeGraph D L)
      (hfin b.1.2.toData K c.1.1.2.toData c.2)
    linarith only [h1, h2, hdist, hm]
  have hgood : good ⟨r, ⟨c, hc⟩, m⟩ := ⟨i, hsub.trans hVU⟩
  have hx : x ∈ floerBall D c.1 c.2 (1 / ((m : ℝ) + 1)) := by
    refine ⟨a, ha, L, (wholeGraph_close_iff hData M D hD a.1.2.toData L c.1.1.2.toData c.2 _).mpr ?_⟩
    rwa [Metric.hausdorffDist_comm]
  exact Set.mem_iUnion₂.mpr ⟨pick ⟨_, hgood⟩, Set.mem_range_self _, hpick ⟨_, hgood⟩ hx⟩

/-- Sequential cluster points in `floerBall` imply `@CompactSpace _ (gromovTopology D)`.
Empty `FloerModuli` (including `X = Empty`, `dim E = 0` at `n = 0`, etc.) is handled directly
without requiring `Nonempty`. -/
theorem compactSpace_of_cluster {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (M : GW.ClosedSymplectic E X) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    (hBalls : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    (hcl : ∀ x : ℕ → FloerModuli σ γm γp,
      ∃ (b : StableTrajectory σ γm γp) (r : ℕ) (L : FloerAuxMarks b.1.2.tree r),
        L.Rigid ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m, N ≤ m ∧ x m ∈ floerBall D b L ε) :
    @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D) := by
  letI : TopologicalSpace (FloerModuli σ γm γp) := gromovTopology D
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  obtain ⟨I, hI, hIcov⟩ := exists_countable_subcover hData M D hD hBalls U hU hcov
  by_contra hno
  push_neg at hno
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · refine hno ∅ (hIcov.trans ?_)
    simp [hIe]
  obtain ⟨e, he⟩ := hI.exists_eq_range hIne
  have hmiss : ∀ m : ℕ, ∃ x : FloerModuli σ γm γp, ∀ j ≤ m, x ∉ U (e j) := by
    intro m
    obtain ⟨x, -, hx⟩ := Set.not_subset.mp (hno ((Finset.range (m + 1)).image e))
    refine ⟨x, fun j hj hxj => hx (Set.mem_iUnion₂.mpr ⟨e j, ?_, hxj⟩)⟩
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))
  choose x hx using hmiss
  obtain ⟨b, r, L, hL, hb⟩ := hcl x
  obtain ⟨i, hiI, hbi⟩ := Set.mem_iUnion₂.mp (hIcov (Set.mem_univ (Quot.mk _ b)))
  obtain ⟨J₀, rfl⟩ : ∃ J₀, e J₀ = i := by rwa [he] at hiI
  have hopen : FloerGromovOpen D (U (e J₀)) := (floerGromovOpen_iff D (U (e J₀))).mp (hU (e J₀))
  obtain ⟨ε, hε, hsub⟩ := hopen b hbi r L hL
  obtain ⟨m, hm, hmem⟩ := hb ε hε J₀
  exact hx m J₀ hm (hsub hmem)

end ModuliCompact

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.CountableSubcover
end
